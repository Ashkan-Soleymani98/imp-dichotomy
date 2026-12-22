import ImpDichotomy.CSP.CoordinateBoundary
import ImpDichotomy.CSP.NonemptyStructuralProjections

/-! # Products retain absence of binary absorbers and centers

A nonempty proper subset of a finite-coordinate product has an inside
tuple with one outside coordinate update. Fixing its other coordinates
is an actual operation homomorphism. Pulling back an absorber, or a
center with the actual nonempty guard, contradicts the corresponding
coordinate hypothesis. Coordinate carriers need not be finite.
-/

namespace ImpDichotomy.CSP.AlgebraicReductions

open Algebra Relations

variable {I : Type} [Fintype I] {A : I → Type} {r : ℕ}

noncomputable def coordinateUpdateHom
    (w : ∀ i, (Fin r → A i) → A i) (hw : ∀ i, IsIdempotent (w i))
    (base : ∀ i, A i) (i : I) : OperationHom (w i) (Relations.productOperation w) := by
  classical
  refine ⟨fun a => Function.update base i a,?_⟩
  intro args
  funext j
  by_cases hji : j = i
  · subst j
    simp only [Relations.productOperation,Function.update_self]
  · simpa only [Relations.productOperation,Function.update_of_ne hji] using (hw j (base j)).symm

theorem product_noProperBinaryAbsorber
    (w : ∀ i, (Fin r → A i) → A i) (hw : ∀ i, IsIdempotent (w i))
    (hno : ∀ i, NoProperBinaryAbsorber (w i)) :
    NoProperBinaryAbsorber (Relations.productOperation w) := by
  classical
  intro C hne hC
  by_contra hproper
  obtain ⟨base,hbase,i,b,hbad⟩ := exists_coordinate_boundary hne hproper
  let f := coordinateUpdateHom w hw base i
  have hf : (f ⁻¹' C).Nonempty := ⟨base i,by simpa [f,coordinateUpdateHom] using hbase⟩
  have heq := hno i (f ⁻¹' C) hf (hC.preimage f)
  have hb : b ∈ f ⁻¹' C := heq.symm ▸ Set.mem_univ b
  exact hbad hb

theorem product_noProperCenter
    (w : ∀ i, (Fin r → A i) → A i)
    (hw : ∀ i, IsSpecialWeakNearUnanimity (w i))
    (hnc : ∀ i, NoProperCenter (w i)) :
    NoProperCenter (Relations.productOperation w) := by
  classical
  intro C hne hC
  by_contra hproper
  obtain ⟨base,hbase,i,b,hbad⟩ := exists_coordinate_boundary hne hproper
  let f := coordinateUpdateHom w (fun j => (hw j).1.1) base i
  have hf : (f ⁻¹' C).Nonempty := ⟨base i,by simpa [f,coordinateUpdateHom] using hbase⟩
  have heq := hnc i (f ⁻¹' C) hf (hC.preimage_of_nonempty f (hw i) hf)
  have hb : b ∈ f ⁻¹' C := heq.symm ▸ Set.mem_univ b
  exact hbad hb

end ImpDichotomy.CSP.AlgebraicReductions
