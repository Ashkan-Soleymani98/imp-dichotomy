import ImpDichotomy.Algebra.AbsorptionImages
import ImpDichotomy.Algebra.MinimalPaths

/-!
# Oriented paths in compatible smooth digraphs

The conventions agree with Barto--Kozik, Section 3: `true` is a forward
edge, `false` a backward edge, and algebraic length counts forward edges
minus backward edges. Smoothness is exactly the existing `IsSubdirect`.
-/

namespace ImpDichotomy.Algebra.SmoothDigraph

variable {D : Type}

def Step (E : Set (D × D)) (forward : Bool) (a b : D) : Prop :=
  if forward then (a, b) ∈ E else (b, a) ∈ E

def Walk (E : Set (D × D)) : List Bool → D → D → Prop
  | [], a, b => a = b
  | dir :: path, a, b => ∃ c, Step E dir a c ∧ Walk E path c b

@[simp] theorem walk_nil (E : Set (D × D)) (a b : D) : Walk E [] a b ↔ a = b := Iff.rfl

@[simp] theorem walk_singleton (E : Set (D × D)) (dir : Bool) (a b : D) :
    Walk E [dir] a b ↔ Step E dir a b := by simp [Walk]

theorem walk_append (E : Set (D × D)) (p q : List Bool) (a b : D) :
    Walk E (p ++ q) a b ↔ ∃ c, Walk E p a c ∧ Walk E q c b := by
  induction p generalizing a with
  | nil => simp [Walk]
  | cons dir p ih => simp only [List.cons_append, Walk, ih]; aesop

theorem Walk.append {E : Set (D × D)} {p q : List Bool} {a b c : D}
    (h : Walk E p a b) (h' : Walk E q b c) : Walk E (p ++ q) a c :=
  (walk_append E p q a c).mpr ⟨b, h, h'⟩

theorem Walk.mono {E F : Set (D × D)} (hEF : E ⊆ F)
    {p : List Bool} {a b : D} (h : Walk E p a b) : Walk F p a b := by
  induction p generalizing a with
  | nil => exact h
  | cons dir p ih =>
    obtain ⟨c, hac, hcb⟩ := h
    refine ⟨c, ?_, ih hcb⟩
    cases dir <;> exact hEF hac

def reversePath (path : List Bool) : List Bool := path.reverse.map Bool.not

theorem Step.reverse {E : Set (D × D)} {dir : Bool} {a b : D}
    (h : Step E dir a b) : Step E (!dir) b a := by cases dir <;> exact h

theorem Walk.reverse {E : Set (D × D)} {path : List Bool} {a b : D}
    (h : Walk E path a b) : Walk E (reversePath path) b a := by
  induction path generalizing a with
  | nil => exact h.symm
  | cons dir path ih =>
    obtain ⟨c, hac, hcb⟩ := h
    have hca : Walk E [!dir] c a := (walk_singleton E _ _ _).mpr hac.reverse
    simpa only [reversePath, List.reverse_cons, List.map_append, List.map_singleton] using
      (ih hcb).append hca

def WeakConnected (E : Set (D × D)) (a b : D) : Prop := ∃ path, Walk E path a b

theorem WeakConnected.refl (E : Set (D × D)) (a : D) : WeakConnected E a a := ⟨[], rfl⟩

theorem WeakConnected.trans {E : Set (D × D)} {a b c : D}
    (h : WeakConnected E a b) (h' : WeakConnected E b c) : WeakConnected E a c := by
  obtain ⟨p, hp⟩ := h
  obtain ⟨q, hq⟩ := h'
  exact ⟨p ++ q, hp.append hq⟩

theorem WeakConnected.symm {E : Set (D × D)} {a b : D}
    (h : WeakConnected E a b) : WeakConnected E b a := by
  obtain ⟨p, hp⟩ := h
  exact ⟨reversePath p, hp.reverse⟩

def component (E : Set (D × D)) (a : D) : Set D := {b | WeakConnected E a b}

def algebraicLength : List Bool → ℤ
  | [] => 0
  | dir :: path => (if dir then 1 else -1) + algebraicLength path

@[simp] theorem algebraicLength_append (p q : List Bool) :
    algebraicLength (p ++ q) = algebraicLength p + algebraicLength q := by
  induction p with
  | nil => simp [algebraicLength]
  | cons dir p ih => simp [algebraicLength, ih, Int.add_assoc]

@[simp] theorem algebraicLength_replicate_true (n : ℕ) :
    algebraicLength (List.replicate n true) = n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [List.replicate_succ, algebraicLength, ih]; omega

@[simp] theorem algebraicLength_replicate_false (n : ℕ) :
    algebraicLength (List.replicate n false) = -(n : ℤ) := by
  induction n with
  | zero => rfl
  | succ n ih => simp [List.replicate_succ, algebraicLength, ih]

@[simp] theorem algebraicLength_reversePath (path : List Bool) :
    algebraicLength (reversePath path) = -algebraicLength path := by
  induction path with
  | nil => rfl
  | cons dir path ih =>
    simp only [reversePath, List.reverse_cons, List.map_append, List.map_singleton,
      algebraicLength_append] at ih ⊢
    cases dir <;> simp [algebraicLength] at ih ⊢ <;> omega

def ComponentLengthOne (E : Set (D × D)) (c : D) : Prop :=
  ∃ a, WeakConnected E c a ∧ ∃ path, Walk E path a a ∧ algebraicLength path = 1

def AlgebraicLengthOne (E : Set (D × D)) : Prop :=
  ∃ a, ∃ path, Walk E path a a ∧ algebraicLength path = 1

theorem ComponentLengthOne.algebraicLengthOne {E : Set (D × D)} {c : D}
    (h : ComponentLengthOne E c) : AlgebraicLengthOne E := by
  obtain ⟨a, _, path, hp, hlen⟩ := h
  exact ⟨a, path, hp, hlen⟩

theorem step_inverse_loop {E : Set (D × D)} (hE : IsSubdirect E) (dir : Bool) (a : D) :
    Walk E [dir, !dir] a a := by
  cases dir with
  | false =>
    obtain ⟨b, hba⟩ := hE.2 a
    exact ⟨b, hba, a, hba, rfl⟩
  | true =>
    obtain ⟨b, hab⟩ := hE.1 a
    exact ⟨b, hab, a, hab, rfl⟩

theorem walk_insert_inverse {E : Set (D × D)} (hE : IsSubdirect E)
    (p q : List Bool) (dir : Bool) {a b : D} (h : Walk E (p ++ q) a b) :
    Walk E (p ++ [dir, !dir] ++ q) a b := by
  obtain ⟨c, hp, hq⟩ := (walk_append E p q a b).mp h
  exact (hp.append (step_inverse_loop hE dir c)).append hq

theorem exists_adjacent_opposite (path : List Bool)
    (htrue : true ∈ path) (hfalse : false ∈ path) :
    ∃ p dir q, path = p ++ dir :: (!dir) :: q := by
  induction path with
  | nil => simp at htrue
  | cons dir path ih =>
    cases path with
    | nil => cases dir <;> simp_all
    | cons next path =>
      cases dir <;> cases next
      · obtain ⟨p, dir, q, hp⟩ := ih (by simpa using htrue) (by simp)
        exact ⟨false :: p, dir, q, congrArg (List.cons false) hp⟩
      · exact ⟨[], false, path, rfl⟩
      · exact ⟨[], true, path, rfl⟩
      · obtain ⟨p, dir, q, hp⟩ := ih (by simp) (by simpa using hfalse)
        exact ⟨true :: p, dir, q, congrArg (List.cons true) hp⟩

theorem eq_replicate_of_all (path : List Bool) (dir : Bool)
    (h : ∀ b ∈ path, b = dir) : path = List.replicate path.length dir := by
  induction path with
  | nil => rfl
  | cons b path ih =>
    have hb := h b (by simp)
    subst b
    simpa only [List.length_cons, List.replicate_succ] using
      congrArg (List.cons dir) (ih (fun b hb => h b (by simp [hb])))

/-- Barto--Kozik Proposition 3.2(i): any oriented path of the same algebraic
length realizes every existing directed path. Opposite adjacent edges are
inserted using smoothness, so no strong-connectivity assumption is needed. -/
theorem walk_of_forward {E : Set (D × D)} (hE : IsSubdirect E)
    (path : List Bool) (n : ℕ) {a b : D}
    (hlen : algebraicLength path = n) (hforward : Walk E (List.replicate n true) a b) :
    Walk E path a b := by
  by_cases htrue : true ∈ path
  · by_cases hfalse : false ∈ path
    · obtain ⟨p, dir, q, hp⟩ := exists_adjacent_opposite path htrue hfalse
      have hlen' : algebraicLength (p ++ q) = n := by
        rw [hp] at hlen
        cases dir <;> simp [algebraicLength] at hlen ⊢ <;> omega
      have hshort := walk_of_forward hE (p ++ q) n hlen' hforward
      rw [hp]
      simpa only [List.append_assoc, List.cons_append, List.nil_append] using
        walk_insert_inverse hE p q dir hshort
    · have hp : path = List.replicate path.length true :=
        eq_replicate_of_all path true (fun b hb => by cases b <;> simp_all)
      have hn : path.length = n := by
        rw [hp, algebraicLength_replicate_true] at hlen
        exact_mod_cast hlen
      simpa only [← hn, ← hp] using hforward
  · have hp : path = List.replicate path.length false :=
      eq_replicate_of_all path false (fun b hb => by cases b <;> simp_all)
    have hz : path.length = 0 ∧ n = 0 := by
      rw [hp, algebraicLength_replicate_false] at hlen
      omega
    have hempty : path = [] := List.length_eq_zero_iff.mp hz.1
    simpa only [hempty, hz.2, List.replicate_zero] using hforward
termination_by path.length
decreasing_by rw [hp]; simp; omega

theorem balanced_refl {E : Set (D × D)} (hE : IsSubdirect E)
    {path : List Bool} (hlen : algebraicLength path = 0) (a : D) : Walk E path a a :=
  walk_of_forward hE path 0 hlen rfl

def pathRelation (E : Set (D × D)) (path : List Bool) : Set (D × D) :=
  {ab | Walk E path ab.1 ab.2}

theorem pathRelation_compatible {k : ℕ} {t : (Fin k → D) → D}
    {E : Set (D × D)} (hE : CompatibleRelation t t E) (path : List Bool) :
    CompatibleRelation t t (pathRelation E path) := by
  intro a b hab
  induction path generalizing a with
  | nil => exact congrArg t (funext hab)
  | cons dir path ih =>
    choose c hac hcb using hab
    refine ⟨t c, ?_, ih c hcb⟩
    cases dir
    · exact hE c a hac
    · exact hE a c hac

end ImpDichotomy.Algebra.SmoothDigraph
