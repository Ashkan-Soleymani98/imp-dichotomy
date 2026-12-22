import ImpDichotomy.CSP.PCLowerLinearPreservation
import ImpDichotomy.CSP.LinearRefinementAncestorRank

/-!
# The PC body call below an earlier linear-capable ancestor profile

The auxiliary minimal linear classes are constructed through an actual
body solution. Their rank is derived from the ancestor kernels and the
literal domain inclusions, rather than assumed for the nonminimal image
domains. PC preservation then uses only strict smaller-initial 9.7 calls.
The ancestor profile is the intended first linear-phase invariant in the
source9.9 construction; its instance-level transport remains separate.
-/

namespace ImpDichotomy.CSP.ScopedInstance

open Algebra AlgebraicReductions

variable {D Z : Type} [Fintype D] [DecidableEq D] [DecidableEq Z]
    {n r bound : ℕ} {w : (Fin r → D) → D} {P : ScopedInstance (Fin n) D}

theorem HasReductionType.pc_preserves_of_linear_ancestor
    {A H : ClosedDomains (X := Fin n) w} (hH : HasReductionType P .pc A H)
    (hA : A.domains=P.domains) (hw : IsSpecialWeakNearUnanimity w) (hr : 2≤r)
    (htables : ∀ c∈P.constraints,IsSubuniverse (powerOperation w) (c.table : Set (c.scope → D)))
    (hcycle : P.IsCycleConsistent) (hirr : P.IsIrreducible) (hsat : P.Solutions.Nonempty)
    (hneH : (P.withDomains H.domains).NonemptyDomains)
    (honeH : (P.withDomains H.domains).IsOneConsistent)
    (ancestors : Finset Z) (B : ClosedDomains (X := Z) w) (parent : Fin n → Z)
    (hparent : ∀ x∈P.vars,parent x∈ancestors)
    (hsub : ∀ x∈P.vars,A.domains x⊆B.domains (parent x))
    (hproper : ∀ z∈ancestors,1<(B.domains z).card → linearKernel (B.operation z)≠⊤)
    (hnontrivial : ∃ z∈ancestors,1<(B.domains z).card)
    (hbound : DomainProfile.domainRank ancestors B.domains≤bound)
    (h97 : SmallerNonlinearIH w bound) : (P.withDomains H.domains).Solutions.Nonempty := by
  classical
  obtain ⟨φ,hφ⟩ := hsat
  have hφA : ∀ x : P.vars,φ x∈A.domains x.val := by
    intro x
    rw [hA]
    exact hφ.1 x
  let L := P.linearClassReduction A φ hφA hw.1.1
  have hL : IsMinimalReductionOfType P .linear A L :=
    P.linearClassReduction_minimal A φ hφA hw.1.1 hr
      (fun x hx => (hH.2 x hx).1) (fun x hx => (hH.2 x hx).2.1)
  have hφL : φ∈(P.withDomains L.domains).Solutions :=
    ⟨fun x => P.linearClassReduction_contains A φ hφA hw.1.1 x,hφ.2⟩
  have hLrank : DomainProfile.domainRank P.vars L.domains<bound :=
    (B.full_linear_refinement_rank_lt_ancestor ancestors P.vars A L parent hparent hsub
      (fun x _ => hL.1.1 x) hw.1.1 hr hL.2 hproper hnontrivial).trans_le hbound
  exact hH.pc_preserves_of_lower_linear_refinement hA hw hr htables hcycle hirr ⟨φ,hφ⟩
    hneH honeH hL ⟨φ,hφL⟩ hLrank h97

end ImpDichotomy.CSP.ScopedInstance
