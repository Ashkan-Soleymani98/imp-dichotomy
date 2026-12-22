import ImpDichotomy.CSP.LinearNonlinearCentralPreservation
import ImpDichotomy.CSP.LinearRefinementAncestorRank

/-!
# Central preservation below an explicit linear-capable ancestor profile

The auxiliary class at every current variable is chosen through an actual
body solution. Proper nontrivial ancestor kernels and literal inclusions
give its strict rank bound. The algebraic linear restriction only requires
absence of binary absorbers in the current domains; centers may be present.
The instance-level existence of this ancestor invariant is separate.
-/

namespace ImpDichotomy.CSP.ScopedInstance

open Algebra AlgebraicReductions

variable {D Z : Type} [Fintype D] [DecidableEq D] [DecidableEq Z]
    {n r bound : ℕ} {w : (Fin r → D) → D}

theorem HasReductionType.central_preserves_of_linear_ancestor
    {P : ScopedInstance (Fin n) D} {A H : ClosedDomains (X := Fin n) w}
    (hH : HasReductionType P .central A H) (hA : A.domains=P.domains)
    (hw : IsSpecialWeakNearUnanimity w) (hr : 2≤r)
    (htables : ∀ c∈P.constraints,IsSubuniverse (powerOperation w) (c.table : Set (c.scope → D)))
    (hcycle : P.IsCycleConsistent) (hirr : P.IsIrreducible) (hsat : P.Solutions.Nonempty)
    (hneH : (P.withDomains H.domains).NonemptyDomains)
    (honeH : (P.withDomains H.domains).IsOneConsistent)
    (hno : ∀ x∈P.vars,NoProperBinaryAbsorber (A.operation x))
    (ancestors : Finset Z) (B : ClosedDomains (X := Z) w) (parent : Fin n → Z)
    (hparent : ∀ x∈P.vars,parent x∈ancestors)
    (hsub : ∀ x∈P.vars,A.domains x⊆B.domains (parent x))
    (hproper : ∀ z∈ancestors,1<(B.domains z).card → linearKernel (B.operation z)≠⊤)
    (hnontrivial : ∃ z∈ancestors,1<(B.domains z).card)
    (hbound : DomainProfile.domainRank ancestors B.domains≤bound)
    (h97 : SmallerNonlinearIH w bound) : (P.withDomains H.domains).Solutions.Nonempty := by
  classical
  obtain ⟨φ,hφ⟩:=hsat
  have hφA : ∀ x : P.vars,φ x∈A.domains x.val := by
    intro x
    rw [hA]
    exact hφ.1 x
  let L:=P.linearClassReduction A φ hφA hw.1.1
  have hL : AlgebraicMinimalLinearReduction P A L:=
    P.linearClassReduction_algebraic A φ hφA hw.1.1 hr hno
  have hφL : φ∈(P.withDomains L.domains).Solutions:=
    ⟨fun x => P.linearClassReduction_contains A φ hφA hw.1.1 x,hφ.2⟩
  have hLrank : DomainProfile.domainRank P.vars L.domains<bound:=
    (B.full_linear_refinement_rank_lt_ancestor ancestors P.vars A L parent hparent hsub
      (fun x _ => hL.subset x) hw.1.1 hr hL.minimal hproper hnontrivial).trans_le hbound
  exact hH.central_preserves_of_lower_algebraic_linear_refinement hA hw hr htables hcycle hirr
    hneH honeH hL ⟨φ,hφL⟩ hLrank h97

end ImpDichotomy.CSP.ScopedInstance
