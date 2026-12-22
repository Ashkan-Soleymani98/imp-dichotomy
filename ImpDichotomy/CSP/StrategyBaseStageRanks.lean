import ImpDichotomy.CSP.StrategyFirstLinearAncestors
import ImpDichotomy.CSP.MinimalReductionRankBounds

/-! # Profile bounds from a displayed source-final base stage

The earlier minimal source prefix is retained for the original consistency
hypothesis. The induction bound starts at its final stage, which can be
strictly smaller than the ambient stage-zero domain profile.
-/

namespace ImpDichotomy.CSP.ScopedInstance.ReductionStrategy

open Algebra

variable {X Y D : Type} [Fintype D] [DecidableEq D] [DecidableEq X] [DecidableEq Y]
    {r : ℕ} {w : (Fin r → D) → D} {P : ScopedInstance Y D} {Q : ScopedInstance X D}

theorem profileRank_le_at_of_minimal_prefix (S : ReductionStrategy P w)
    (hw : IsSpecialWeakNearUnanimity w) (hr : 2≤r)
    (i j : Fin (S.length+1)) (hij : i≤j)
    (hprefix : ∀ k : Fin S.length,k.succ≤j →
      IsMinimalReductionOfType P (S.kinds k) (S.stages k.castSucc) (S.stages k.succ)) :
    S.profileRank j≤S.profileRank i := by
  revert i
  induction j using Fin.induction with
  | zero =>
      intro i hi
      have heq : i=0 := Fin.ext (by change i.val=0; have : i.val≤0:=hi; omega)
      subst i
      exact Nat.le_refl _
  | succ j ih =>
      intro i hij
      by_cases heq : i=j.succ
      · subst i
        exact Nat.le_refl _
      · have hprev : i≤j.castSucc := by
          have hne : i.val≠j.val+1 := fun h => heq (Fin.ext h)
          change i.val≤j.val
          have hle : i.val≤j.val+1:=hij
          omega
        have hbound := ih (fun k hk => hprefix k
          (hk.trans (by change j.val≤j.val+1; omega))) i hprev
        exact ((hprefix j (le_refl _)).domainRank_lt (S.proper j) hw hr).le.trans hbound

theorem comapped_profileRank_le_between (S : ReductionStrategy P w) (f : X → Y)
    (hmin : ∀ k : Fin S.length,IsMinimalReductionOfType Q (S.kinds k)
      ((S.stages k.castSucc).comap f) ((S.stages k.succ).comap f))
    (hw : IsSpecialWeakNearUnanimity w) (hr : 2≤r)
    (i j : Fin (S.length+1)) (hij : i≤j) :
    DomainProfile.domainRank Q.vars ((S.stages j).comap f).domains≤
      DomainProfile.domainRank Q.vars ((S.stages i).comap f).domains := by
  have hanti : Antitone (fun k : Fin (S.length+1) =>
      DomainProfile.domainRank Q.vars ((S.stages k).comap f).domains) :=
    Fin.antitone_iff_succ_le.mpr (fun k => (hmin k).domainRank_le hw hr)
  exact hanti hij

end ImpDichotomy.CSP.ScopedInstance.ReductionStrategy
