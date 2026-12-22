import ImpDichotomy.Complexity.MaintainedCrucialFibres
import ImpDichotomy.CSP.LinearClassPresentation

/-! # The exact reported native domains are actual minimal linear-kernel classes -/

namespace ImpDichotomy.Complexity.MaintainedLinearChartMachine

open Algebra CSP CSP.AlgebraicReductions

variable {D : Type} [Fintype D] [DecidableEq D] {m n : ℕ}
variable (w : (Fin m → D) → D) (hm : 2 ≤ m)
    (P : ScopedInstance (Fin n) D) (hclosed : ∀ x,IsSubuniverse w (P.domains x : Set D))
    (hne : P.NonemptyDomains) (raw : ScopedInstanceMachine.Data (D := D))
    (hraw : ScopedInstanceMachine.Represents P raw)

theorem nativeDomains_iff_class_mem (z : LinearSolutionImage.Space w hm raw) (x : P.vars)
    (a : (P.domains x.val : Set D)) :
    a∈nativeDomains w hm P hclosed hne raw hraw z x ↔
      a.val∈(LinearSolutionImage.classesFromCoordinates w hm P hclosed hne raw hraw z x).val := by
  let b := LinearSolutionImage.classesFromCoordinates w hm P hclosed hne raw hraw z x
  change LinearSolutionImage.codeMap w P hclosed x a=b ↔ a.val∈b.val
  rw [LinearFibre.mem_class_iff w (P.domains x.val) b.val (hclosed x.val) b.property]
  exact ⟨fun h => ⟨a.property,congrArg Subtype.val h⟩,fun h => Subtype.ext h.2⟩

theorem nativeDomains_is_kernel_class (z : LinearSolutionImage.Space w hm raw) (x : P.vars) :
    ∃ a : (P.domains x.val : Set D),nativeDomains w hm P hclosed hne raw hraw z x=
      {b | (linearKernel (restrictedOperation (hclosed x.val))).setoid.r a b} := by
  obtain ⟨a,ha⟩ := LinearSolutionImage.codeMap_surjective w P hclosed x
    (LinearSolutionImage.classesFromCoordinates w hm P hclosed hne raw hraw z x)
  refine ⟨a,?_⟩
  ext b
  change LinearSolutionImage.codeMap w P hclosed x b=_ ↔ _
  rw [←ha]
  constructor
  · intro h
    exact (linearKernel (restrictedOperation (hclosed x.val))).setoid.symm
      ((LinearKernelCodeMachine.block_eq_iff w (P.domains x.val) (hclosed x.val) b a).mp (congrArg Subtype.val h))
  · intro h
    exact Subtype.ext ((LinearKernelCodeMachine.block_eq_iff w (P.domains x.val) (hclosed x.val) b a).mpr
      ((linearKernel (restrictedOperation (hclosed x.val))).setoid.symm h))

theorem nativeDomains_minimal_linear (hw : IsIdempotent w)
    (z : LinearSolutionImage.Space w hm raw) (x : P.vars) :
    IsMinimalNonemptySubuniverseOf (IsLinearSubuniverse (restrictedOperation (hclosed x.val)))
      (nativeDomains w hm P hclosed hne raw hraw z x) := by
  obtain ⟨a,ha⟩ := nativeDomains_is_kernel_class w hm P hclosed hne raw hraw z x
  rw [ha]
  letI : Nonempty (P.domains x.val : Set D) := ⟨a⟩
  let c := linearKernel (restrictedOperation (hclosed x.val))
  refine ⟨⟨a,c.setoid.refl a⟩,
    linear_class_isLinearSubuniverse (restrictedOperation_idempotent _ hw) c (linearKernel_quotient_isLinear hm) a,?_⟩
  intro C hCne hCsub hClinear
  obtain ⟨b,hb⟩ := hCne
  apply Set.Subset.antisymm hCsub
  intro d hd
  exact hClinear.2 b hb d (c.setoid.trans (c.setoid.symm (hCsub hb)) hd)

end ImpDichotomy.Complexity.MaintainedLinearChartMachine
