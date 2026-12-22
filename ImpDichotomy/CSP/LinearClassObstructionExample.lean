import ImpDichotomy.CSP.OverlappingObstructionFreeSubalgebras
import ImpDichotomy.CSP.EmptyCenterCounterexample
import ImpDichotomy.CSP.LinearTransport
import ImpDichotomy.Algebra.PrimeSumLinearity
import ImpDichotomy.CSP.CenterConstructions
import ImpDichotomy.CSP.MinimalLinearClassReduction

/-!
# A center-free special WNU whose minimal linear class has a proper center

This tests a proposed repair of the source-9.9 induction measure. Two
overlapping affine two-element subalgebras force the whole algebra to
have no proper nonempty binary absorber or center. Its actual nontrivial
linear-kernel class is the Boolean majority algebra, which has a proper
center. Thus obstruction freedom cannot simply be inherited by classes.
-/

namespace ImpDichotomy.CSP.AlgebraicReductions.LinearClassObstructionExample

open Algebra
open scoped BigOperators

def operation (a : Fin 3 → Fin 3) : Fin 3 :=
  if a 0=2 then
    if a 1=2 then a 2 else if a 2=2 then a 1 else 2
  else if a 1=2 then
    if a 2=2 then a 0 else 2
  else if a 2=2 then 2 else if a 0=a 1 then a 0 else a 2

theorem special : IsSpecialWeakNearUnanimity operation := by
  unfold IsSpecialWeakNearUnanimity IsWeakNearUnanimity pointed oneException operation
  decide +kernel

def side (t : Fin 2) : Set (Fin 3) := {a | a=t.castSucc ∨ a=2}

instance side_decidable (t : Fin 2) : DecidablePred (fun a => a∈side t) :=
  fun a => inferInstanceAs (Decidable (a=t.castSucc ∨ a=2))

instance side_nonempty (t : Fin 2) : Nonempty (side t) := ⟨⟨2,Or.inr rfl⟩⟩

theorem side_closed (t : Fin 2) : IsSubuniverse operation (side t) := by
  revert t
  unfold IsSubuniverse operation side
  decide +kernel

def code (a : Fin 3) : ZMod 2 := if a=2 then 1 else 0
def fieldOperation (a : Fin 3 → ZMod 2) : ZMod 2 := ∑ i,a i

theorem field_linear : IsLinear fieldOperation := by
  apply isLinear_of_prime_sum_equiv (p := 2) (by
    unfold IsIdempotent fieldOperation
    decide +kernel) (by decide) (Equiv.refl _)
  intro a
  rfl

def sideHom (t : Fin 2) : OperationHom (restrictedOperation (side_closed t)) fieldOperation where
  toFun a := code a.val
  map_operation := by
    intro a
    change code (operation (fun i => (a i).val))=fieldOperation (fun i => code (a i).val)
    revert a
    fin_cases t <;> unfold code operation fieldOperation <;> decide +kernel

theorem sideHom_injective (t : Fin 2) : Function.Injective (sideHom t) := by
  intro a b h
  apply Subtype.ext
  have ha := a.property
  have hb := b.property
  change code a.val=code b.val at h
  rcases ha with ha | ha <;> rcases hb with hb | hb
  · exact ha.trans hb.symm
  · rw [ha,hb] at h
    fin_cases t <;> simp [code] at h
  · rw [ha,hb] at h
    fin_cases t <;> simp [code] at h
  · exact ha.trans hb.symm

theorem side_linear (t : Fin 2) : IsLinear (restrictedOperation (side_closed t)) :=
  field_linear.of_injective_hom (sideHom t) (sideHom_injective t) (by decide)

theorem sides_cover : side 0∪side 1=Set.univ := by
  ext a
  fin_cases a <;> simp [side]

theorem sides_overlap : (side 0∩side 1).Nonempty := ⟨2,Or.inr rfl,Or.inr rfl⟩

theorem no_binary : NoProperBinaryAbsorber operation :=
  noProperBinaryAbsorber_of_overlapping_cover (side 0) (side 1) (side_closed 0) (side_closed 1)
    sides_cover sides_overlap (IsLinear.noProperBinaryAbsorber (side_linear 0))
      (IsLinear.noProperBinaryAbsorber (side_linear 1))

theorem no_center : NoProperCenter operation :=
  noProperCenter_of_overlapping_cover (side 0) (side 1) (side_closed 0) (side_closed 1)
    sides_cover sides_overlap (IsLinear.noProperCenter (side_linear 0) (by decide))
      (IsLinear.noProperCenter (side_linear 1) (by decide))

def quotientHom : OperationHom operation fieldOperation where
  toFun := code
  map_operation := by
    intro a
    change code (operation a)=fieldOperation (fun i => code (a i))
    revert a
    unfold code operation fieldOperation
    decide +kernel

theorem kernel_01 : (linearKernel operation).setoid.r 0 1 := by
  intro c hc
  apply Quotient.exact
  have h := hc.pointed_eq (0 : Fin 3) (c.quotientHom 0) (c.quotientHom 1)
  rw [←c.quotientHom.map_pointed] at h
  exact h

theorem kernel_iff_code (a b : Fin 3) :
    (linearKernel operation).setoid.r a b ↔ code a=code b := by
  constructor
  · intro h
    have hlinear : IsLinear quotientHom.kernelCongruence.quotientOperation :=
      field_linear.of_injective_hom quotientHom.kernelQuotientHom
        quotientHom.kernelQuotientHom_injective (by decide)
    exact linearKernel_le quotientHom.kernelCongruence hlinear a b h
  · intro h
    fin_cases a <;> fin_cases b
    all_goals first
      | exact (linearKernel operation).setoid.refl _
      | exact kernel_01
      | exact (linearKernel operation).setoid.symm kernel_01
      | exact (by simp [code] at h)

def majorityClass : Set (Fin 3) := {a | a≠2}

instance majorityClass_decidable : DecidablePred (fun a => a∈majorityClass) :=
  fun a => inferInstanceAs (Decidable (a≠(2 : Fin 3)))

theorem majorityClass_closed : IsSubuniverse operation majorityClass := by
  unfold IsSubuniverse operation majorityClass
  decide +kernel

theorem actual_kernel_class : {a : Fin 3 | (linearKernel operation).setoid.r 0 a}=majorityClass := by
  ext a
  rw [Set.mem_setOf_eq,kernel_iff_code]
  fin_cases a <;> decide

theorem majorityClass_minimal_linear :
    IsMinimalNonemptySubuniverseOf (IsLinearSubuniverse operation) majorityClass := by
  rw [←actual_kernel_class]
  exact linearKernel_class_isMinimal special.1.1 (by decide) 0

def majorityHom : OperationHom (restrictedOperation majorityClass_closed) EmptyCenterFixture.majority where
  toFun a := decide (a.val=1)
  map_operation := by
    intro a
    change decide (operation (fun i => (a i).val)=1)=
      EmptyCenterFixture.majority (fun i => decide ((a i).val=1))
    revert a
    unfold operation EmptyCenterFixture.majority
    decide +kernel

theorem majorityHom_surjective : Function.Surjective majorityHom := by
  intro b
  cases b
  · exact ⟨⟨0,by decide⟩,rfl⟩
  · exact ⟨⟨1,by decide⟩,rfl⟩

theorem class_has_proper_center : ¬NoProperCenter (restrictedOperation majorityClass_closed) := by
  intro hno
  let C : Set majorityClass := majorityHom ⁻¹' ({false} : Set Bool)
  have hC : IsCenter (restrictedOperation majorityClass_closed) C :=
    EmptyCenterFixture.false_singleton_center.preimage majorityHom majorityHom_surjective
      (restrictedOperation_isSpecialWeakNearUnanimity majorityClass_closed special)
  have hne : C.Nonempty := ⟨⟨0,by decide⟩,rfl⟩
  have hfull := hno C hne hC
  have hmem : (⟨1,by decide⟩ : majorityClass)∈C := hfull.symm ▸ Set.mem_univ _
  change true=false at hmem
  cases hmem

end ImpDichotomy.CSP.AlgebraicReductions.LinearClassObstructionExample
