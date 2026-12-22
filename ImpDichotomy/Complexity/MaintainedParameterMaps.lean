import ImpDichotomy.Complexity.MaintainedCrucialClassDomains
import ImpDichotomy.CSP.AffineSumParameterMaps

/-!
# Actual full mixed-prime parameter chart and quotient operation homomorphisms

Every current keyed direction word is used, including repeated and zero
words. Idempotence is transported from the original operation through
onto kernel-code maps, so the actual arbitrary maintained anchor commutes
with the arity sum. No supplied chart-homomorphism premise is used.
-/

namespace ImpDichotomy.Complexity.MaintainedLinearChartMachine

open Algebra CSP CSP.Heterogeneous LinearKernelWitnessCatalogue LinearEquationDictionary ActiveLinearCoordinateMachine
open scoped BigOperators

variable {D : Type} [Fintype D] [DecidableEq D] {m n : ℕ}

abbrev Parameters (w : (Fin m → D) → D) (hm : 2 ≤ m) (charts : Data) :=
  ∀ q : primePalette w hm,Fin (lookup (charts,q.val)).2.length → ZMod q.val

noncomputable instance parametersFintype (w : (Fin m → D) → D) (hm : 2 ≤ m) (charts : Data) :
    Fintype (Parameters w hm charts) := by
  letI : ∀ q : primePalette w hm,NeZero q.val := fun q => ⟨(primePalette_primes w hm q.property).ne_zero⟩
  infer_instance

noncomputable def parameterDirections (w : (Fin m → D) → D) (hm : 2 ≤ m)
    (raw : ScopedInstanceMachine.Data (D := D)) (charts : Data) :
    Parameters w hm charts →+ LinearSolutionImage.Space w hm raw where
  toFun v q := ∑ j : Fin (lookup (charts,q.val)).2.length,
    v q j • LinearSolutionImage.wordVector q.val (columns w hm q.val raw).length ((lookup (charts,q.val)).2.get j)
  map_zero' := by funext q; simp
  map_add' a b := by
    funext q i
    simp only [Pi.add_apply,add_smul,Finset.sum_apply,Pi.smul_apply,Finset.sum_add_distrib]

noncomputable def parameterChart (w : (Fin m → D) → D) (hm : 2 ≤ m)
    (raw : ScopedInstanceMachine.Data (D := D)) (charts : Data) (v : Parameters w hm charts) :
    LinearSolutionImage.Space w hm raw := anchor w hm raw charts + parameterDirections w hm raw charts v

variable (w : (Fin m → D) → D) (hm : 2 ≤ m)
    (P : ScopedInstance (Fin n) D) (hclosed : ∀ x,IsSubuniverse w (P.domains x : Set D))
    (hne : P.NonemptyDomains) (raw : ScopedInstanceMachine.Data (D := D))
    (hraw : ScopedInstanceMachine.Represents P raw)

abbrev LocalGroup (x : P.vars) :=
  ∀ j : Fin (variableWitness w hm P hclosed hne x).dimension,ZMod ((variableWitness w hm P hclosed hne x).prime j)

noncomputable def localQuotientHom (x : P.vars) :
    OperationHom (restrictedOperation (hclosed x.val)) (sumOperation (G := LocalGroup w hm P hclosed hne x) (k := m)) where
  toFun a := (variableWitness w hm P hclosed hne x).equiv (LinearSolutionImage.codeMap w P hclosed x a)
  map_operation args := by
    have h := (LinearSolutionImage.codeHom w P hclosed hne x).map_operation args
    change LinearSolutionImage.codeMap w P hclosed x (restrictedOperation (hclosed x.val) args)=
      operation w (variableSubset w P hclosed hne x) (fun i => LinearSolutionImage.codeMap w P hclosed x (args i)) at h
    funext j
    have hj := (congrArg (fun a => (variableWitness w hm P hclosed hne x).equiv a j) h).trans
      (congrFun ((variableWitness w hm P hclosed hne x).map_operation _) j)
    simpa only [sumOperation,Finset.sum_apply] using hj

theorem localQuotientHom_surjective (x : P.vars) : Function.Surjective (localQuotientHom w hm P hclosed hne x) :=
  (variableWitness w hm P hclosed hne x).equiv.surjective.comp (LinearSolutionImage.codeMap_surjective w P hclosed x)

theorem localQuotientHom_kernel (x : P.vars) (a b : (P.domains x.val : Set D)) :
    localQuotientHom w hm P hclosed hne x a=localQuotientHom w hm P hclosed hne x b ↔
      (AlgebraicReductions.linearKernel (restrictedOperation (hclosed x.val))).setoid.r a b := by
  change (variableWitness w hm P hclosed hne x).equiv _=(variableWitness w hm P hclosed hne x).equiv _ ↔ _
  rw [Equiv.apply_eq_iff_eq]
  exact ⟨fun h => (LinearKernelCodeMachine.block_eq_iff w _ (hclosed x.val) a b).mp (congrArg Subtype.val h),
    fun h => Subtype.ext ((LinearKernelCodeMachine.block_eq_iff w _ (hclosed x.val) a b).mpr h)⟩

noncomputable def inverseCoordinatesHom : OperationHom (sumOperation (G := LinearSolutionImage.Space w hm raw) (k := m))
    (LinearSolutionImage.classOperation w P hclosed hne) where
  toFun := LinearSolutionImage.classesFromCoordinates w hm P hclosed hne raw hraw
  map_operation args := by
    apply LinearSolutionImage.coordinates_injective w hm P hclosed hne raw hraw
    rw [LinearSolutionImage.coordinates_classesFromCoordinates]
    have h := (LinearSolutionImage.coordinatesHom w hm P hclosed hne raw hraw).map_operation
      (fun i => LinearSolutionImage.classesFromCoordinates w hm P hclosed hne raw hraw (args i))
    change LinearSolutionImage.coordinates w hm P hclosed hne raw hraw
      (LinearSolutionImage.classOperation w P hclosed hne
        (fun i => LinearSolutionImage.classesFromCoordinates w hm P hclosed hne raw hraw (args i)))=
          sumOperation (fun i => LinearSolutionImage.coordinates w hm P hclosed hne raw hraw
            (LinearSolutionImage.classesFromCoordinates w hm P hclosed hne raw hraw (args i))) at h
    simpa only [LinearSolutionImage.coordinates_classesFromCoordinates] using h.symm

noncomputable def localCoordinatesHom : OperationHom (LinearSolutionImage.classOperation w P hclosed hne)
    (Relations.productOperation (fun x => sumOperation (G := LocalGroup w hm P hclosed hne x) (k := m))) where
  toFun a x := (variableWitness w hm P hclosed hne x).equiv (a x)
  map_operation args := by
    funext x
    change (variableWitness w hm P hclosed hne x).equiv
      (operation w (variableSubset w P hclosed hne x) (fun i => args i x))=
        sumOperation (fun i => (variableWitness w hm P hclosed hne x).equiv (args i x))
    funext j
    simpa only [sumOperation,Finset.sum_apply] using
      congrFun ((variableWitness w hm P hclosed hne x).map_operation (fun i => args i x)) j

include P hclosed hne hraw in
theorem space_sum_idempotent (hw : IsIdempotent w) :
    IsIdempotent (sumOperation (G := LinearSolutionImage.Space w hm raw) (k := m)) := by
  apply (LinearSolutionImage.coordinatesHom w hm P hclosed hne raw hraw).idempotent_of_surjective
    (LinearSolutionImage.coordinates_surjective w hm P hclosed hne raw hraw)
  intro a
  funext x
  exact (LinearSolutionImage.codeHom w P hclosed hne x).idempotent_of_surjective
    (LinearSolutionImage.codeMap_surjective w P hclosed x) (restrictedOperation_idempotent _ hw) (a x)

noncomputable def parameterChartHom (hw : IsIdempotent w) (charts : Data) :
    OperationHom (sumOperation (G := Parameters w hm charts) (k := m))
      (sumOperation (G := LinearSolutionImage.Space w hm raw) (k := m)) where
  toFun := parameterChart w hm raw charts
  map_operation args := by
    change anchor w hm raw charts + parameterDirections w hm raw charts (∑ j,args j)=
      ∑ j,(anchor w hm raw charts + parameterDirections w hm raw charts (args j))
    rw [map_sum,Finset.sum_add_distrib]
    exact congrArg (fun a => a+∑ j,parameterDirections w hm raw charts (args j))
      (space_sum_idempotent w hm P hclosed hne raw hraw hw (anchor w hm raw charts)).symm

noncomputable def actualSumParameterMap (hw : IsIdempotent w) (charts : Data) :
    SumParameterMap (X := P.vars) (L := LocalGroup w hm P hclosed hne) (V := Parameters w hm charts) (k := m) :=
  (localCoordinatesHom w hm P hclosed hne).comp
    ((inverseCoordinatesHom w hm P hclosed hne raw hraw).comp
      (parameterChartHom w hm P hclosed hne raw hraw hw charts))

end ImpDichotomy.Complexity.MaintainedLinearChartMachine
