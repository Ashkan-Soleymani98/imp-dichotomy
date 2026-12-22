import ImpDichotomy.CSP.StrategySuffixes

/-! # Exact final-stage equality for suffix strategies -/

namespace ImpDichotomy.CSP.ScopedInstance.ReductionStrategy

variable {X D : Type} {r : ℕ} {w : (Fin r → D) → D} {P : ScopedInstance X D}

theorem suffix_final (S : ReductionStrategy P w) (k : ℕ) (hk : k ≤ S.length) :
    (S.suffix k hk).stages (Fin.last (S.suffix k hk).length) = S.stages (Fin.last S.length) := by
  change S.stages ⟨k + (S.length - k), _⟩ = S.stages (Fin.last S.length)
  congr 1
  apply Fin.ext
  exact Nat.add_sub_of_le hk

end ImpDichotomy.CSP.ScopedInstance.ReductionStrategy
