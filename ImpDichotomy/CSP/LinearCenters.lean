import ImpDichotomy.CSP.CenterAbsorption
import ImpDichotomy.CSP.StructuralSubuniverses

/-!
# Linear algebras have no proper nonempty center

This is the center-exclusion part of Zhuk Lemma 7.21. It follows from the
checked finite center absorbing term and the actual additive-group proof
that a nonempty absorbing subuniverse of a linear algebra is full.
-/

namespace ImpDichotomy.CSP.AlgebraicReductions

open Algebra

variable {D : Type} {r : ℕ}

theorem IsCenter.eq_univ_of_linear {w : (Fin r → D) → D}
    (hr : 2 ≤ r) (hlinear : IsLinear w) {C : Set D}
    (hC : IsCenter w C) (hne : C.Nonempty) : C = Set.univ :=
  hlinear.absorber_eq_univ hne (hC.absorbs hr)

theorem IsLinear.noProperCenter {w : (Fin r → D) → D}
    (hlinear : IsLinear w) (hr : 2 ≤ r) : NoProperCenter w :=
  fun _ hne hC => hC.eq_univ_of_linear hr hlinear hne

end ImpDichotomy.CSP.AlgebraicReductions
