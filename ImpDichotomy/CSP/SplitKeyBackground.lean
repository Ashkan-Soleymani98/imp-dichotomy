import ImpDichotomy.CSP.CongruenceMergeFamilies
import ImpDichotomy.CSP.SplitRestrictedMerging

/-!
# The actual T2 restricted solution background

The background consists of the two split values of actual restricted T2
solutions.  Its pairs satisfy both actual stable-cover constraints and
every actual remaining coordinate congruence.  The previously proved
actual merge makes it disjoint from the literal Upsilon presentation.
Thus the key-family obstruction applies to the concrete split system.
-/

namespace ImpDichotomy.CSP.Heterogeneous.ForkData

open Algebra AlgebraicReductions Relations OrbitCover

variable {X : Type} {A : X → Type} {m k : ℕ} [DecidableEq X]
    {P : System X A m} [∀ j : Fin m, DecidableEq (P.constraint j).Index]
    {w : ∀ x, (Fin k → A x) → A x} (F : ForkData P w) [∀ x, Finite (A x)]
    {x : X} [Fintype (A x)]

def splitOtherIntersection (p q : OccurrenceAt P x) : OperationCongruence (w x) :=
  intersectCongruenceSet (F.splitOtherCongruences x (F.congruenceAt p) (F.congruenceAt q))

def splitBackground (p q : OccurrenceAt P x) (D : ∀ y, Set (A y)) (B : Finset (A x)) :
    Set (Fin 2 → B) :=
  {b | ∃ a : ∀ y : SplitVariable.Variable x, A (SplitVariable.parent x y),
    a ∈ (F.splitSystem p q).restrictedSolutions (fun y => D (SplitVariable.parent x y)) ∧
    ∀ i, a (.inl i) = (b i).val}

omit [Fintype (A x)] in
theorem splitBackground_nonempty_of_solution (p q : OccurrenceAt P x)
    (D : ∀ y, Set (A y)) (B : Finset (A x)) (hD : D x = (↑B : Set (A x)))
    {a : ∀ y : SplitVariable.Variable x, A (SplitVariable.parent x y)}
    (ha : a ∈ (F.splitSystem p q).restrictedSolutions (fun y => D (SplitVariable.parent x y))) :
    (F.splitBackground p q D B).Nonempty := by
  let b : Fin 2 → B := fun i => ⟨a (.inl i), by
    have hi := ha.2 (.inl i)
    change a (.inl i) ∈ D x at hi
    rwa [hD] at hi⟩
  exact ⟨b, a, ha, fun _ => rfl⟩

omit [Fintype (A x)] in
theorem splitBackground_covers (p q : OccurrenceAt P x)
    (D : ∀ y, Set (A y)) (B : Finset (A x)) {b : Fin 2 → B}
    (hb : b ∈ F.splitBackground p q D B) :
    ((b 0).val, (b 1).val) ∈ chosenStableCover (F.irreducibleAt p) ∧
      ((b 0).val, (b 1).val) ∈ chosenStableCover (F.irreducibleAt q) := by
  obtain ⟨a, ha, hfree⟩ := hb
  have hfirst : chosenStableCover (F.irreducibleAt p) ∈ F.splitTables p q := by
    simp [splitTables]
  have hsecond : chosenStableCover (F.irreducibleAt q) ∈ F.splitTables p q := by
    simp [splitTables]
  constructor
  · have h := SplitVariable.pair_mem_of_solution P x (F.splitSide x (F.congruenceAt q))
      (F.splitTables p q) ha.1 hfirst
    rwa [hfree 0, hfree 1] at h
  · have h := SplitVariable.pair_mem_of_solution P x (F.splitSide x (F.congruenceAt q))
      (F.splitTables p q) ha.1 hsecond
    rwa [hfree 0, hfree 1] at h

omit [Fintype (A x)] in
theorem splitBackground_other (p q : OccurrenceAt P x)
    (D : ∀ y, Set (A y)) (B : Finset (A x)) {b : Fin 2 → B}
    (hb : b ∈ F.splitBackground p q D B) :
    (F.splitOtherIntersection p q).setoid.r (b 0).val (b 1).val := by
  obtain ⟨a, ha, hfree⟩ := hb
  intro e he
  have hmem : congruencePairs e ∈ F.splitTables p q := by
    apply List.mem_append_right
    exact (F.mem_splitOtherPairs_iff x _ _ _).mpr ⟨e, he.1, he.2.1, he.2.2, rfl⟩
  have h := SplitVariable.pair_mem_of_solution P x (F.splitSide x (F.congruenceAt q))
    (F.splitTables p q) ha.1 hmem
  rwa [hfree 0, hfree 1] at h

theorem splitBackground_original_disjoint (p q : OccurrenceAt P x)
    (hinj : ∀ j : Fin m, Function.Injective (P.constraint j).scope)
    (D : ∀ y, Set (A y)) (B : Finset (A x)) (hD : D x = (↑B : Set (A x)))
    (hunsat : P.restrictedSolutions D = ∅) :
    Disjoint (F.splitBackground p q D B)
      ((CongruenceMerge.originalPresentation (F.congruenceAt p) (F.congruenceAt q)
        (F.splitOtherIntersection p q)).relation (fun _ => B)) := by
  apply Set.disjoint_left.mpr
  intro b hb hsol
  obtain ⟨a, ha, hfree⟩ := hb
  rw [CongruenceMerge.originalPresentation_relation] at hsol
  obtain ⟨z, hz, hfirst, hsecond, hother⟩ := hsol
  apply F.split_with_upsilon_unsatisfiable p q hinj D hunsat
  refine ⟨a, ha, z, ?_, ?_, ?_, ?_⟩
  · rwa [hD]
  · rwa [hfree 0]
  · rwa [hfree 1]
  · intro e he
    rw [hfree 1]
    exact hother e he

end ImpDichotomy.CSP.Heterogeneous.ForkData
