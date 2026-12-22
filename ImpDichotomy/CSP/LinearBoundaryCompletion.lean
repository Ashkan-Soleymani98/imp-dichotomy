import ImpDichotomy.CSP.LinearCoordinateProjections

/-!
# The literal internal-domain completion in source 9.9

Boundary coordinates receive specified minimal linear subuniverses.
Every other coordinate receives the actual image of the boundary-restricted
body relation. The resulting body is subdirect, has exactly the same rows
as the boundary-restricted body, and all its domains are nonempty linear
subuniverses. Internal domains are not asserted to be minimal.

The required boundary-restricted row remains explicit here. In source 9.9
it must be obtained from the earlier strategy and the three-copy witnesses.
-/

namespace ImpDichotomy.CSP.AlgebraicReductions

open Algebra Relations

variable {I : Type} [DecidableEq I] {A : I → Type}

def boundaryRestriction (free : Finset I) (C : ∀ i, Set (A i)) (i : I) : Set (A i) :=
  if i∈free then C i else Set.univ

def boundaryCompletion (R : Set (∀ i,A i)) (free : Finset I)
    (C : ∀ i,Set (A i)) (i : I) : Set (A i) :=
  if i∈free then C i else restrictedCoordinateImage R (boundaryRestriction free C) i

@[simp] theorem boundaryRestriction_of_mem (free : Finset I) (C : ∀ i,Set (A i))
    {i : I} (hi : i∈free) : boundaryRestriction free C i=C i := if_pos hi

@[simp] theorem boundaryRestriction_of_not_mem (free : Finset I) (C : ∀ i,Set (A i))
    {i : I} (hi : i∉free) : boundaryRestriction free C i=Set.univ := if_neg hi

@[simp] theorem boundaryCompletion_of_mem (R : Set (∀ i,A i)) (free : Finset I)
    (C : ∀ i,Set (A i)) {i : I} (hi : i∈free) : boundaryCompletion R free C i=C i := if_pos hi

@[simp] theorem boundaryCompletion_of_not_mem (R : Set (∀ i,A i)) (free : Finset I)
    (C : ∀ i,Set (A i)) {i : I} (hi : i∉free) :
    boundaryCompletion R free C i=restrictedCoordinateImage R (boundaryRestriction free C) i := if_neg hi

theorem boundaryRestriction_mem_iff (free : Finset I) (C : ∀ i,Set (A i))
    (row : ∀ i,A i) :
    (∀ i,row i∈boundaryRestriction free C i) ↔ ∀ i∈free,row i∈C i := by
  constructor
  · intro h i hi
    simpa only [boundaryRestriction_of_mem free C hi] using h i
  · intro h i
    by_cases hi : i∈free
    · simpa only [boundaryRestriction_of_mem free C hi] using h i hi
    · simp only [boundaryRestriction_of_not_mem free C hi,Set.mem_univ]

theorem boundaryCompletion_rows (R : Set (∀ i,A i)) (free : Finset I)
    (C : ∀ i,Set (A i)) (row : ∀ i,A i) (hrow : row∈R) :
    (∀ i,row i∈boundaryCompletion R free C i) ↔ ∀ i∈free,row i∈C i := by
  constructor
  · intro h i hi
    simpa only [boundaryCompletion_of_mem R free C hi] using h i
  · intro h i
    by_cases hi : i∈free
    · simpa only [boundaryCompletion_of_mem R free C hi] using h i hi
    · rw [boundaryCompletion_of_not_mem R free C hi]
      exact ⟨row,hrow,(boundaryRestriction_mem_iff free C row).mpr h,rfl⟩

theorem boundaryCompletion_nonempty (R : Set (∀ i,A i)) (free : Finset I)
    (C : ∀ i,Set (A i)) (hne : ∃ row∈R,∀ i∈free,row i∈C i) :
    ∀ i,(boundaryCompletion R free C i).Nonempty := by
  obtain ⟨row,hrow,hrowC⟩ := hne
  exact fun i => ⟨row i,(boundaryCompletion_rows R free C row hrow).mpr hrowC i⟩

variable [Fintype I] [∀ i,Fintype (A i)] {r : ℕ}

theorem boundaryRestriction_linear (w : ∀ i,(Fin r → A i) → A i)
    (free : Finset I) (C : ∀ i,Set (A i))
    (hC : ∀ i∈free,IsLinearSubuniverse (w i) (C i)) :
    ∀ i,IsLinearSubuniverse (w i) (boundaryRestriction free C i) := by
  intro i
  by_cases hi : i∈free
  · rw [boundaryRestriction_of_mem free C hi]
    exact hC i hi
  · rw [boundaryRestriction_of_not_mem free C hi]
    exact ⟨isSubuniverse_univ _,fun _ _ _ _ => Set.mem_univ _⟩

theorem boundaryCompletion_linear (w : ∀ i,(Fin r → A i) → A i) (hr : 2 ≤ r)
    {R : Set (∀ i,A i)} (hR : IsSubuniverse (productOperation w) R)
    (hsub : IsSubdirectRelation R) (free : Finset I) (C : ∀ i,Set (A i))
    (hC : ∀ i∈free,IsLinearSubuniverse (w i) (C i))
    (hne : ∃ row∈R,∀ i∈free,row i∈C i)
    (hno : ∀ i,NoProperBinaryAbsorber (w i)) :
    ∀ i,IsLinearSubuniverse (w i) (boundaryCompletion R free C i) := by
  intro i
  by_cases hi : i∈free
  · rw [boundaryCompletion_of_mem R free C hi]
    exact hC i hi
  · rw [boundaryCompletion_of_not_mem R free C hi]
    apply linear_restrictedCoordinateImage_of_nonempty w hr hR _
      (boundaryRestriction_linear w free C hC) _ i (hsub i) (hno i)
    obtain ⟨row,hrow,hrowC⟩ := hne
    exact ⟨row,hrow,(boundaryRestriction_mem_iff free C row).mpr hrowC⟩

theorem boundaryCompletion_subdirect (w : ∀ i,(Fin r → A i) → A i) (hr : 2 ≤ r)
    {R : Set (∀ i,A i)} (hR : IsSubuniverse (productOperation w) R)
    (hsub : IsSubdirectRelation R) (free : Finset I) (C : ∀ i,Set (A i))
    (hmin : ∀ i∈free,IsMinimalNonemptySubuniverseOf (IsLinearSubuniverse (w i)) (C i))
    (hne : ∃ row∈R,∀ i∈free,row i∈C i)
    (hno : ∀ i,NoProperBinaryAbsorber (w i)) :
    ∀ i,∀ a∈boundaryCompletion R free C i,
      ∃ row∈R,(∀ j,row j∈boundaryCompletion R free C j) ∧ row i=a := by
  have hlin := boundaryRestriction_linear w free C (fun i hi => (hmin i hi).2.1)
  have hne' : ∃ row∈R,∀ i,row i∈boundaryRestriction free C i := by
    obtain ⟨row,hrow,hrowC⟩ := hne
    exact ⟨row,hrow,(boundaryRestriction_mem_iff free C row).mpr hrowC⟩
  intro i a ha
  have himage : a∈restrictedCoordinateImage R (boundaryRestriction free C) i := by
    by_cases hi : i∈free
    · have heq := minimal_linear_restrictedCoordinateImage w hr hR _ hlin hne' i
        (hsub i) (hno i) (by simpa only [boundaryRestriction_of_mem free C hi] using hmin i hi)
      rw [heq,boundaryRestriction_of_mem free C hi]
      simpa only [boundaryCompletion_of_mem R free C hi] using ha
    · simpa only [boundaryCompletion_of_not_mem R free C hi] using ha
  obtain ⟨row,hrow,hrowC,hrowi⟩ := himage
  exact ⟨row,hrow,(boundaryCompletion_rows R free C row hrow).mpr
    ((boundaryRestriction_mem_iff free C row).mp hrowC),hrowi⟩

end ImpDichotomy.CSP.AlgebraicReductions
