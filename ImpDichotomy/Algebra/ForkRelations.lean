import ImpDichotomy.Algebra.IdentifiedFunctionality

/-!
# The auxiliary fork relation

This is the actual primitive-positive relation B′ in Pinsker math/0211420,
Lemma 2.1.9. Its last two coordinates are two possible last coordinates
of an original tuple after existentially forgetting the first coordinate.
-/

namespace ImpDichotomy.Algebra.OperationClone

variable {D : Type} {n : ℕ}

def forkRelation (R : Set (Fin (n + 2) → D)) : Set (Fin (n + 2) → D) :=
  {a | ∃ x, Fin.cons x (Fin.init a) ∈ R ∧
    Fin.cons x (Fin.snoc (Fin.init (Fin.init a)) (a (Fin.last (n + 1)))) ∈ R}

theorem forkRelation_invariant {C : OperationClone D}
    {R : Set (Fin (n + 2) → D)} (hR : C.Invariant R) : C.Invariant (forkRelation R) := by
  classical
  intro m f hf a ha
  choose x hx hy using ha
  refine ⟨f x, ?_, ?_⟩
  · convert hR m f hf (fun r => Fin.cons (x r) (Fin.init (a r))) hx using 1
    funext q
    refine Fin.cases ?_ (fun q => ?_) q <;> rfl
  · convert hR m f hf (fun r =>
        Fin.cons (x r) (Fin.snoc (Fin.init (Fin.init (a r))) ((a r) (Fin.last (n + 1))))) hy using 1
    funext q
    refine Fin.cases ?_ (fun q => ?_) q
    · rfl
    · refine Fin.lastCases ?_ (fun q => ?_) q <;>
        simp only [Fin.cons_succ, Fin.snoc_last, Fin.snoc_castSucc, Fin.init_def, powerOperation]

theorem forkRelation_contains_last_equality
    {R : Set (Fin (n + 2) → D)}
    (hproj : ((fun a : Fin (n + 2) → D => Fin.tail a) '' R) = Set.univ) :
    coordinateHyperplane (Fin.last n).castSucc (Fin.last (n + 1)) ⊆ forkRelation R := by
  intro a ha
  have hmem : Fin.init a ∈ (fun b : Fin (n + 2) → D => Fin.tail b) '' R :=
    hproj.symm ▸ Set.mem_univ _
  obtain ⟨b, hb, hba⟩ := hmem
  have hfirst : Fin.cons (b 0) (Fin.init a) ∈ R := by
    rw [← hba, Fin.cons_self_tail]
    exact hb
  refine ⟨b 0, hfirst, ?_⟩
  have hlast : a (Fin.last (n + 1)) = (Fin.init a) (Fin.last n) := ha.symm
  rw [hlast, Fin.snoc_init_self]
  exact hfirst

theorem forkRelation_mem_snoc_iff {R : Set (Fin (n + 2) → D)}
    (a : Fin (n + 1) → D) (b : D) :
    Fin.snoc a b ∈ forkRelation R ↔
      ∃ x, Fin.cons x a ∈ R ∧ Fin.cons x (Fin.snoc (Fin.init a) b) ∈ R := by
  simp only [forkRelation, Set.mem_setOf_eq, Fin.init_snoc, Fin.snoc_last]

theorem forkRelation_has_outside_last_equality
    {R : Set (Fin (n + 2) → D)}
    (hfork : ∃ a ∈ R, ∃ b ∈ R,
      (∀ q, q ≠ Fin.last (n + 1) → a q = b q) ∧
        a (Fin.last (n + 1)) ≠ b (Fin.last (n + 1))) :
    ∃ a ∈ forkRelation R,
      a ∉ coordinateHyperplane (Fin.last n).castSucc (Fin.last (n + 1)) := by
  obtain ⟨a, ha, b, hb, hoff, hdiff⟩ := hfork
  let c : Fin (n + 2) → D := Fin.snoc (Fin.tail a) (b (Fin.last (n + 1)))
  have h0 : a 0 = b 0 := hoff 0 (by simp)
  have hsecond : Fin.cons (a 0) (Fin.snoc (Fin.init (Fin.tail a)) (b (Fin.last (n + 1)))) = b := by
    funext q
    refine Fin.cases ?_ (fun q => ?_) q
    · exact h0
    · refine Fin.lastCases ?_ (fun q => ?_) q
      · change (Fin.snoc (Fin.init (Fin.tail a)) (b (Fin.last (n + 1)))) (Fin.last n) =
          b (Fin.last (n + 1))
        exact Fin.snoc_last _ _
      · simp only [Fin.cons_succ, Fin.snoc_castSucc, Fin.init_def, Fin.tail_def]
        exact hoff _ (by simp)
  refine ⟨c, ?_, ?_⟩
  · apply (forkRelation_mem_snoc_iff (Fin.tail a) (b (Fin.last (n + 1)))).mpr
    refine ⟨a 0, ?_, ?_⟩
    · simpa only [Fin.cons_self_tail] using ha
    · rw [hsecond]
      exact hb
  · change c (Fin.last n).castSucc ≠ c (Fin.last (n + 1))
    simpa only [c, Fin.snoc_castSucc, Fin.snoc_last, Fin.tail_def, Fin.succ_last] using hdiff

theorem forkRelation_last_eq_of_first_eq
    {R : Set (Fin (n + 4) → D)}
    (hfunctional : ∀ a ∈ R, ∀ b ∈ R,
      a 1 = a 2 → b 1 = b 2 →
      (∀ q, q ≠ Fin.last (n + 3) → a q = b q) → a = b)
    {a : Fin (n + 4) → D} (ha : a ∈ forkRelation R) (hfirst : a 0 = a 1) :
    a (Fin.last (n + 2)).castSucc = a (Fin.last (n + 3)) := by
  obtain ⟨x, hx, hy⟩ := ha
  have hleft : (Fin.cons x (Fin.init a) : Fin (n + 4) → D) 1 =
      (Fin.cons x (Fin.init a) : Fin (n + 4) → D) 2 := hfirst
  have hright : (Fin.cons x (Fin.snoc (Fin.init (Fin.init a)) (a (Fin.last (n + 3)))) :
      Fin (n + 4) → D) 1 =
      (Fin.cons x (Fin.snoc (Fin.init (Fin.init a)) (a (Fin.last (n + 3)))) :
      Fin (n + 4) → D) 2 := by
    change (Fin.snoc (Fin.init (Fin.init a)) (a (Fin.last (n + 3))))
        ((0 : Fin (n + 2)).castSucc) =
      (Fin.snoc (Fin.init (Fin.init a)) (a (Fin.last (n + 3))))
        ((1 : Fin (n + 2)).castSucc)
    simpa only [Fin.snoc_castSucc, Fin.init_def] using hfirst
  have heq := hfunctional _ hx _ hy hleft hright (by
    intro q
    refine Fin.cases ?_ (fun q => ?_) q
    · intro _
      rfl
    · refine Fin.lastCases ?_ (fun q => ?_) q
      · intro hq
        exact False.elim (hq (Fin.succ_last _))
      · intro _
        simp only [Fin.cons_succ, Fin.snoc_castSucc, Fin.init_def])
  have hlast := congrFun heq (Fin.last (n + 2)).succ
  simpa only [Fin.cons_succ, Fin.snoc_last, Fin.init_def] using hlast

end ImpDichotomy.Algebra.OperationClone
