import ImpDichotomy.CSP.ConstraintSemantics
import ImpDichotomy.CSP.NativeDomainRestrictions

/-! # Actual restricted solutions pull back to every coordinate of an expanded cover -/

namespace ImpDichotomy.CSP.Heterogeneous

open Relations

variable {X Y : Type} {A : X → Type} {m l : ℕ}
    {P : System X A m} {parent : Y → X} {Q : System Y (fun y => A (parent y)) l}

theorem ExpandedCovering.restricted_subdirect
    (hQ : ExpandedCovering P parent Q) (B : ∀ x,Set (A x))
    (hsub : IsSubdirectRelation (P.restrictDomains B).Solutions) :
    IsSubdirectRelation (Q.restrictDomains (fun y => B (parent y))).Solutions := by
  intro y b
  obtain ⟨a,ha,hay⟩ := hsub (parent y) b
  refine ⟨fun z => a (parent z),?_,hay⟩
  change (fun y => (a (parent y)).val)∈Q.Solutions
  exact hQ.solution_pullback (a := fun x => (a x).val) ha

end ImpDichotomy.CSP.Heterogeneous
