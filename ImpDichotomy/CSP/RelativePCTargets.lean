import ImpDichotomy.CSP.StructuralFamilyPullbacks
import ImpDichotomy.CSP.StructuralTransport

/-! # Actual PC targets after a nonempty one-of-four restriction -/

namespace ImpDichotomy.CSP.ScopedInstance

open Algebra AlgebraicReductions

variable {X D : Type} [Fintype D] [DecidableEq D] {r : ℕ}
    {w : (Fin r → D) → D} {P : ScopedInstance X D}

theorem HasReductionType.pc_target_restriction
    {kind : ReductionKind} {A B top : ClosedDomains (X := X) w}
    (hstep : HasReductionType P kind A B)
    (hw : IsSpecialWeakNearUnanimity w) (hr : 2 ≤ r)
    (htop : ∀ x ∈ P.vars, IsPCSubuniverse (A.operation x) (A.relative top x))
    (hmeet : ∀ x ∈ P.vars, (B.domains x ∩ top.domains x).Nonempty) :
    ∀ x ∈ P.vars, IsPCSubuniverse (B.operation x) (B.relative top x) := by
  intro x hx
  let hwA := restrictedOperation_isSpecialWeakNearUnanimity (A.closed x) hw
  have hB := (hstep.coordinate_family (fun _ : Unit => x) (fun _ => hx)).coordinate ()
  have hne : (A.relative B x ∩ A.relative top x).Nonempty := by
    obtain ⟨a,ha⟩ := hmeet x hx
    exact ⟨⟨a,hstep.1 x (Finset.mem_inter.mp ha).1⟩,
      (Finset.mem_inter.mp ha).1,(Finset.mem_inter.mp ha).2⟩
  have htransport := structural_intersection_transport_of_nonempty hwA hr
    (kind := .pc) hB (htop x hx) hne
  let f : OperationHom (B.operation x) (restrictedOperation (hB.closed hwA)) :=
    { toFun := fun a => ⟨⟨a.val,hstep.1 x a.property⟩,a.property⟩
      map_operation := fun _ => Subtype.ext (Subtype.ext rfl) }
  have hf : Function.Surjective f := by
    intro a
    exact ⟨⟨a.val.val,a.property⟩,Subtype.ext (Subtype.ext rfl)⟩
  exact IsPCSubuniverse.preimage_of_surjective f hf
    (restrictedOperation_isSpecialWeakNearUnanimity (B.closed x) hw) htransport

end ImpDichotomy.CSP.ScopedInstance
