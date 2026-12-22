import ImpDichotomy.Algebra.SmoothDigraphPowers

/-!
# Directed bridges between vertices of a smooth part

Every vertex on a directed path, inside the ambient induced subgraph, between
two vertices of its smooth part also belongs to the smooth part. The proof
adjoins all such bridge vertices at once and checks smoothness directly.
-/

namespace ImpDichotomy.Algebra.SmoothDigraph

variable {D : Type}

theorem walkOn_append_iff (E : Set (D × D)) (B : Set D) (p q : List Bool) (a b : D) :
    WalkOn E B (p ++ q) a b ↔ ∃ c, WalkOn E B p a c ∧ WalkOn E B q c b := by
  induction p generalizing a with
  | nil =>
    constructor
    · intro h
      exact ⟨a, ⟨rfl, h.source_mem⟩, h⟩
    · rintro ⟨c, ⟨rfl, _⟩, h⟩
      exact h
  | cons dir p ih =>
    simp only [List.cons_append, WalkOn, ih]
    aesop

@[simp] theorem walkOn_singleton (E : Set (D × D)) (B : Set D) (dir : Bool) (a b : D) :
    WalkOn E B [dir] a b ↔ a ∈ B ∧ Step E dir a b ∧ b ∈ B := by
  simp [WalkOn]

theorem WalkOn.forward_append {E : Set (D × D)} {B : Set D} {n m : ℕ} {a b c : D}
    (h : WalkOn E B (List.replicate n true) a b)
    (h' : WalkOn E B (List.replicate m true) b c) :
    WalkOn E B (List.replicate (n + m) true) a c := by
  rw [List.replicate_add]
  exact h.append h'

theorem mem_smoothPart_of_forward_bridge {E : Set (D × D)} {B : Set D}
    {a b x : D} (ha : a ∈ smoothPart E B) (hb : b ∈ smoothPart E B)
    {n m : ℕ} (hax : WalkOn E B (List.replicate n true) a x)
    (hxb : WalkOn E B (List.replicate m true) x b) : x ∈ smoothPart E B := by
  let C := smoothPart E B
  let S : Set D := {z | ∃ a ∈ C, ∃ b ∈ C, ∃ n m : ℕ,
    WalkOn E B (List.replicate n true) a z ∧ WalkOn E B (List.replicate m true) z b}
  have hSB : S ⊆ B := by
    rintro z ⟨a, ha, b, hb, n, m, haz, hzb⟩
    exact hzb.source_mem
  have hC : SmoothOn E C := smoothPart_smooth E B
  have hCB : C ⊆ B := smoothPart_subset E B
  have hCS : C ⊆ S := by
    intro z hz
    exact ⟨z, hz, z, hz, 0, 0, ⟨rfl, hCB hz⟩, ⟨rfl, hCB hz⟩⟩
  have hS : SmoothOn E S := by
    rintro z ⟨a, ha, b, hb, n, m, haz, hzb⟩
    constructor
    · cases m with
      | zero =>
        have hzC : z ∈ C := hzb.1.symm ▸ hb
        obtain ⟨y, hy, hzy⟩ := (hC z hzC).1
        exact ⟨y, hCS hy, hzy⟩
      | succ m =>
        rw [List.replicate_succ] at hzb
        obtain ⟨hzB, y, hzy, hyb⟩ := hzb
        have hzyPath : WalkOn E B [true] z y :=
          (walkOn_singleton E B true z y).mpr ⟨hzB, hzy, hyb.source_mem⟩
        exact ⟨y, ⟨a, ha, b, hb, n + 1, m, haz.forward_append hzyPath, hyb⟩, hzy⟩
    · cases n with
      | zero =>
        have hzC : z ∈ C := haz.1 ▸ ha
        obtain ⟨y, hy, hyz⟩ := (hC z hzC).2
        exact ⟨y, hCS hy, hyz⟩
      | succ n =>
        have hrep : List.replicate (n + 1) true = List.replicate n true ++ [true] := by
          rw [List.replicate_add]
          rfl
        rw [hrep] at haz
        obtain ⟨y, hay, hyz⟩ := (walkOn_append_iff E B _ _ a z).mp haz
        obtain ⟨hyB, hyzEdge, hzB⟩ := (walkOn_singleton E B true y z).mp hyz
        exact ⟨y, ⟨a, ha, b, hb, n, 1 + m, hay, hyz.forward_append hzb⟩, hyzEdge⟩
  exact ⟨S, hSB, hS, a, ha, b, hb, n, m, hax, hxb⟩

theorem walkOn_forward_smoothPart {E : Set (D × D)} {B : Set D}
    {n : ℕ} {a b : D} (h : WalkOn E B (List.replicate n true) a b)
    (ha : a ∈ smoothPart E B) (hb : b ∈ smoothPart E B) :
    WalkOn E (smoothPart E B) (List.replicate n true) a b := by
  induction n generalizing a with
  | zero => exact ⟨h.1, ha⟩
  | succ n ih =>
    rw [List.replicate_succ] at h ⊢
    obtain ⟨haB, c, hac, hcb⟩ := h
    have hacPath : WalkOn E B [true] a c :=
      (walkOn_singleton E B true a c).mpr ⟨haB, hac, hcb.source_mem⟩
    have hc := mem_smoothPart_of_forward_bridge (n := 1) (m := n) ha hb hacPath hcb
    exact ⟨ha, c, hac, ih hcb hc⟩

end ImpDichotomy.Algebra.SmoothDigraph
