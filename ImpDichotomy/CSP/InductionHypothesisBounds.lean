import ImpDichotomy.CSP.StrategyCriticalityMutualInduction

/-! # Exact restriction of the source induction hypotheses to smaller bounds -/

namespace ImpDichotomy.CSP.ScopedInstance

variable {D : Type} [Fintype D] [DecidableEq D] {r : ℕ} {w : (Fin r → D) → D}
    {small large : ℕ}

theorem SmallerNonlinearIH.mono (h : SmallerNonlinearIH w large) (hle : small≤large) :
    SmallerNonlinearIH w small := by
  intro n P A B kind hrank
  exact h P A B kind (hrank.trans_le hle)

theorem SmallerStrategyCriticalityIH.mono (h : SmallerStrategyCriticalityIH w large) (hle : small≤large) :
    SmallerStrategyCriticalityIH w small := by
  intro n P S hS hrank
  exact h P S hS (hrank.trans_le hle)

theorem EarlierConnectedCoverIH.mono (h : EarlierConnectedCoverIH w large) (hle : small≤large) :
    EarlierConnectedCoverIH w small := by
  intro n m B T P inst hinj hP kind hmin hproper hrank
  exact h B T P hinj hP kind hmin hproper (hrank.trans hle)

end ImpDichotomy.CSP.ScopedInstance
