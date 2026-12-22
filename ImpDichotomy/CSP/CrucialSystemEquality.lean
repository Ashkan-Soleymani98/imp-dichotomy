import ImpDichotomy.CSP.CrucialInstances

/-! # Cruciality transport through literal native system equality

Decision procedures for the same argument equality are subsingletons;
the explicit instances carried by the two presentations cannot change
the no-dummy or weakening propositions.
-/

namespace ImpDichotomy.CSP.Heterogeneous

variable {X : Type} {A : X → Type} {m r : ℕ} {P Q : System X A m}
    [iP : ∀ j, DecidableEq (P.constraint j).Index] [iQ : ∀ j, DecidableEq (Q.constraint j).Index]
    {w : ∀ x, (Fin r → A x) → A x} {D : ∀ x, Set (A x)}

theorem System.IsCrucialConstraint.of_system_eq {selected : Fin m}
    (hcr : P.IsCrucialConstraint w D selected) (heq : P=Q) : Q.IsCrucialConstraint w D selected := by
  cases heq
  have hi : iP=iQ := Subsingleton.elim _ _
  cases hi
  exact hcr

theorem System.IsCrucial.of_system_eq
    (hcr : P.IsCrucial w D) (heq : P=Q) : Q.IsCrucial w D := by
  cases heq
  have hi : iP=iQ := Subsingleton.elim _ _
  cases hi
  exact hcr

end ImpDichotomy.CSP.Heterogeneous
