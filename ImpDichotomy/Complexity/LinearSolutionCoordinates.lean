import ImpDichotomy.Complexity.LinearSolutionImage

/-!
# Actual inverse active coordinates and onto kernel-code maps

The inverse groups the literal active coordinate slots by their original
variable witnesses. No quotient-solution lifting assumption is used.
-/

namespace ImpDichotomy.Complexity.LinearSolutionImage

open Algebra CSP LinearKernelWitnessCatalogue LinearEquationDictionary ActiveLinearCoordinateMachine

variable {D : Type} [Fintype D] [DecidableEq D] {m n : ℕ}
variable (w : (Fin m → D) → D) (hm : 2 ≤ m)
    (P : ScopedInstance (Fin n) D) (hclosed : ∀ x,IsSubuniverse w (P.domains x : Set D))
    (hne : P.NonemptyDomains) (raw : ScopedInstanceMachine.Data (D := D))
    (hraw : ScopedInstanceMachine.Represents P raw)

noncomputable def classesFromCoordinates (z : Space w hm raw) : Classes w P := fun x =>
  (variableWitness w hm P hclosed hne x).equiv.symm (fun j =>
    z ⟨(variableWitness w hm P hclosed hne x).prime j,
      QuotientPointDictionary.witness_prime_mem w hm (variableSubset w P hclosed hne x) j⟩
      (coordinateEquivalence w hm P hclosed hne _ raw hraw ⟨⟨x,j⟩,rfl⟩))

theorem coordinates_classesFromCoordinates (z : Space w hm raw) :
    coordinates w hm P hclosed hne raw hraw
      (classesFromCoordinates w hm P hclosed hne raw hraw z)=z := by
  funext q i
  let slot := (coordinateEquivalence w hm P hclosed hne q.val raw hraw).symm i
  have hslot : coordinateEquivalence w hm P hclosed hne q.val raw hraw slot=i :=
    (coordinateEquivalence w hm P hclosed hne q.val raw hraw).apply_symm_apply i
  rw [←hslot,coordinates_at_slot]
  rcases q with ⟨p,hp⟩
  rcases slot with ⟨⟨x,j⟩,hprime⟩
  dsimp only at hprime
  subst p
  simp only [classesFromCoordinates,Equiv.apply_symm_apply,CSP.PrimeAffine.primeCastHom_rfl]

theorem coordinates_surjective : Function.Surjective (coordinates w hm P hclosed hne raw hraw) :=
  fun z => ⟨classesFromCoordinates w hm P hclosed hne raw hraw z,
    coordinates_classesFromCoordinates w hm P hclosed hne raw hraw z⟩

noncomputable def coordinatesEquiv : Classes w P ≃ Space w hm raw :=
  Equiv.ofBijective (coordinates w hm P hclosed hne raw hraw)
    ⟨coordinates_injective w hm P hclosed hne raw hraw,
      coordinates_surjective w hm P hclosed hne raw hraw⟩

noncomputable def codeMap (x : P.vars) (a : (P.domains x.val : Set D)) :
    LinearKernelCodeMachine.quotientDomain w (P.domains x.val) :=
  ⟨LinearKernelCodeMachine.block w (P.domains x.val) a.val,
    LinearKernelCodeMachine.block_mem w (P.domains x.val) (hclosed x.val) a⟩

theorem codeMap_surjective (x : P.vars) : Function.Surjective (codeMap w P hclosed x) := by
  obtain ⟨e,he⟩ := LinearKernelCodeMachine.exists_quotient_equiv w (P.domains x.val) (hclosed x.val)
  intro b
  let a := (e.symm b).out
  refine ⟨a,Subtype.ext ?_⟩
  change LinearKernelCodeMachine.block w (P.domains x.val) a.val=b.val
  rw [←he a,show Quotient.mk _ a=e.symm b from Quotient.out_eq _]
  exact congrArg Subtype.val (e.apply_symm_apply b)

noncomputable def codeHom (x : P.vars) : OperationHom (restrictedOperation (hclosed x.val))
    (LinearKernelWitnessCatalogue.operation w (variableSubset w P hclosed hne x)) where
  toFun := codeMap w P hclosed x
  map_operation args := Subtype.ext (LinearKernelCodeMachine.operation_block w (P.domains x.val) (hclosed x.val) args).symm

end ImpDichotomy.Complexity.LinearSolutionImage
