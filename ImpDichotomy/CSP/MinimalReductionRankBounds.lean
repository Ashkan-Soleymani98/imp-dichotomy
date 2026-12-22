import ImpDichotomy.CSP.ActiveDomainProfiles
import ImpDichotomy.CSP.ClosedDomainComaps

/-! # Nonincreasing ranks for actual minimal steps with possible stuttering

A projected step may leave every selected domain unchanged. Its profile is
then equal, while every proper minimal projected step strictly lowers it.
The surrounding strategy itself need not be minimal.
-/

namespace ImpDichotomy.CSP.ScopedInstance

open Algebra

variable {X Y D : Type} [Fintype D] [DecidableEq D] [DecidableEq X] [DecidableEq Y]
    {r : ℕ} {w : (Fin r → D) → D}

namespace ReductionStrategy

variable {P : ScopedInstance Y D} {Q : ScopedInstance X D}

theorem comapped_profileRank_le (S : ReductionStrategy P w) (f : X → Y)
    (hmin : ∀ i : Fin S.length,IsMinimalReductionOfType Q (S.kinds i)
      ((S.stages i.castSucc).comap f) ((S.stages i.succ).comap f))
    (hw : IsSpecialWeakNearUnanimity w) (hr : 2≤r) (k : Fin (S.length+1)) :
    DomainProfile.domainRank Q.vars ((S.stages k).comap f).domains≤
      DomainProfile.domainRank Q.vars ((S.stages 0).comap f).domains := by
  induction k using Fin.induction with
  | zero => exact Nat.le_refl _
  | succ k ih => exact ((hmin k).domainRank_le hw hr).trans ih

end ReductionStrategy
end ImpDichotomy.CSP.ScopedInstance
