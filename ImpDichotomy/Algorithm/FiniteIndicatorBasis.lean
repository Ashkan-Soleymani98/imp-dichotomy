import ImpDichotomy.Algorithm.SparseQueryCoefficients
import ImpDichotomy.Algorithm.NumberedComponentCoefficients

/-! # Local blocks of an actual flattened indicator basis vector -/

namespace ImpDichotomy.Algorithm

open ImpDichotomy.Reconstruction ImpDichotomy.LinearAlgebra

variable {D : Type} [DecidableEq D] {k n d : ℕ}

def finiteIndicatorBasis (domain : D ≃ Fin k) (U : SmallSupport (Fin n) d) (a : U.val → D) :
    IndicatorSpace (Fin n) D d :=
  finiteIndicatorCoordinatesEquiv domain d
    (Pi.single (finiteIndicatorCoordinateEquiv domain d ⟨U,a⟩) 1)

theorem finiteIndicatorBasis_same (domain : D ≃ Fin k) (U : SmallSupport (Fin n) d) (a : U.val → D) :
    finiteIndicatorBasis domain U a U=Pi.single a 1 := by
  funext b
  rw [finiteIndicatorBasis,finiteIndicator_basis_apply]
  simp only [Equiv.apply_eq_iff_eq,Sigma.mk.inj_iff,heq_eq_eq,true_and,Pi.single_apply]

omit [DecidableEq D] in
theorem finiteIndicatorBasis_other (domain : D ≃ Fin k) (U S : SmallSupport (Fin n) d)
    (a : U.val → D) (hne:S≠U) : finiteIndicatorBasis domain U a S=0 := by
  funext b
  rw [finiteIndicatorBasis,finiteIndicator_basis_apply]
  have hn : finiteIndicatorCoordinateEquiv domain d ⟨S,b⟩ ≠ finiteIndicatorCoordinateEquiv domain d ⟨U,a⟩ := by
    intro h
    exact hne (congrArg Sigma.fst ((finiteIndicatorCoordinateEquiv domain d).injective h))
  simp only [if_neg hn,Pi.zero_apply]

end ImpDichotomy.Algorithm
