import ImpDichotomy.CSP.MinimalLinearClassReduction

/-! # Every minimal linear coordinate with a proper kernel shrinks

The argument uses an actual kernel class through a retained element.
Minimality makes that class the whole retained coordinate. It does not
assert properness for coordinates with a universal kernel.
-/

namespace ImpDichotomy.CSP.ScopedInstance

open Algebra AlgebraicReductions

variable {X D : Type} [Fintype D] [DecidableEq X] [DecidableEq D]
    {r : ℕ} {w : (Fin r → D) → D} {P : ScopedInstance X D}

theorem IsMinimalReductionOfType.linear_domain_ne_of_kernel_ne_top
    {E L : ClosedDomains (X := X) w} (hL : IsMinimalReductionOfType P .linear E L)
    (hid : IsIdempotent w) (hr : 2≤r) (x : P.vars)
    (hker : linearKernel (E.operation x.val)≠⊤) : L.domains x.val≠E.domains x.val := by
  intro heq
  obtain ⟨a,ha⟩ := (hL.2 x.val x.property).1
  letI : Nonempty (E.domains x.val : Set D) := ⟨a⟩
  let c := linearKernel (E.operation x.val)
  let K : Set (E.domains x.val : Set D) := {b | c.setoid.r a b}
  have hKne : K.Nonempty := ⟨a,c.setoid.refl a⟩
  have hKlin : IsLinearSubuniverse (E.operation x.val) K :=
    linear_class_isLinearSubuniverse (restrictedOperation_idempotent (E.closed x.val) hid)
      c (linearKernel_quotient_isLinear hr) a
  have hKsub : K⊆E.relative L x.val := by
    intro b _
    change b.val∈L.domains x.val
    rw [heq]
    exact b.property
  have hKeq : K=E.relative L x.val := (hL.2 x.val x.property).2.2 K hKne hKsub hKlin
  have hfull (b : (E.domains x.val : Set D)) : c.setoid.r a b := by
    have hb : b∈E.relative L x.val := by
      change b.val∈L.domains x.val
      rw [heq]
      exact b.property
    have hbK : b∈K := hKeq.symm ▸ hb
    exact hbK
  apply hker
  apply (OperationCongruence.eq_top_iff c).mpr
  intro b d
  exact c.setoid.trans (c.setoid.symm (hfull b)) (hfull d)

end ImpDichotomy.CSP.ScopedInstance
