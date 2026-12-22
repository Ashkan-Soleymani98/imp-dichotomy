import ImpDichotomy.CSP.InitialStrategies
import ImpDichotomy.CSP.StrategyExtensions
import ImpDichotomy.CSP.StrategyInitialIdentities

/-! # Compressing literal stuttering minimal strategies

Source 9.9 permits a reduction that is proper on the body but unchanged
on the replacement instance. This separate finite sequence records those
actual minimal steps without asserting properness. When every ambient
name is declared, a nonproper step has literally equal closed domains.
Deleting precisely those steps constructs an ordinary proper minimal
ReductionStrategy with the exact same final domains.
-/

namespace ImpDichotomy.CSP.ScopedInstance

open Algebra AlgebraicReductions

variable {X D : Type} {r : ℕ}

structure StutteringStrategy (P : ScopedInstance X D) (w : (Fin r → D) → D) where
  length : ℕ
  stages : Fin (length+1) → ClosedDomains (X := X) w
  initial : (stages 0).domains=P.domains
  kinds : Fin length → ReductionKind
  step : ∀ i : Fin length, IsMinimalReductionOfType P (kinds i) (stages i.castSucc) (stages i.succ)
  oneConsistent : ∀ i, (P.withDomains (stages i).domains).IsOneConsistent
  nonempty : ∀ i, (P.withDomains (stages i).domains).NonemptyDomains
  nullary : P.NullaryFeasible

namespace StutteringStrategy

variable [Fintype X] [DecidableEq X] [DecidableEq D]
    {w : (Fin r → D) → D} {P : ScopedInstance X D}

theorem closedDomains_eq_of_not_proper (hvars : P.vars=Finset.univ)
    (A B : ClosedDomains (X := X) w) (h : ¬IsProperReduction P A B) : A=B := by
  apply ClosedDomains.eq_of_domains_eq
  funext x
  have hx : x∈P.vars := hvars.symm ▸ Finset.mem_univ x
  by_contra hne
  exact h ⟨x,hx,Ne.symm hne⟩

theorem exists_minimal_strategy_at (S : StutteringStrategy P w) (hvars : P.vars=Finset.univ)
    (i : Fin (S.length+1)) :
    ∃ T : ReductionStrategy P w, T.IsMinimal ∧
      T.stages (Fin.last T.length) = S.stages i ∧ T.length ≤ i.val := by
  classical
  induction i using Fin.induction with
  | zero =>
    have hone : P.IsOneConsistent := by simpa only [S.initial] using S.oneConsistent 0
    have hne : P.NonemptyDomains := by simpa only [S.initial] using S.nonempty 0
    let T := P.initialStrategy (S.stages 0) S.initial hone hne S.nullary
    exact ⟨T,P.initialStrategy_minimal (S.stages 0) S.initial hone hne S.nullary,
      rfl,Nat.le_refl 0⟩
  | succ i ih =>
    obtain ⟨T,hT,hfinal,hlen⟩ := ih
    have hstep : IsMinimalReductionOfType P (S.kinds i)
        (T.stages (Fin.last T.length)) (S.stages i.succ) := by
      rw [hfinal]
      exact S.step i
    by_cases hp : IsProperReduction P (T.stages (Fin.last T.length)) (S.stages i.succ)
    · let U := T.extend (S.kinds i) (S.stages i.succ) hstep.1 hp (S.oneConsistent i.succ) (S.nonempty i.succ)
      refine ⟨U,T.extend_isMinimal hT (S.kinds i) (S.stages i.succ) hstep.1 hp
        (S.oneConsistent i.succ) (S.nonempty i.succ) hstep,?_,?_⟩
      · exact T.extend_last_stage (S.kinds i) (S.stages i.succ) hstep.1 hp
          (S.oneConsistent i.succ) (S.nonempty i.succ)
      · exact Nat.succ_le_succ hlen
    · exact ⟨T,hT,closedDomains_eq_of_not_proper hvars _ _ hp,hlen.trans (Nat.le_succ i.val)⟩

theorem exists_minimal_strategy (S : StutteringStrategy P w) (hvars : P.vars=Finset.univ) :
    ∃ T : ReductionStrategy P w, T.IsMinimal ∧
      T.stages (Fin.last T.length) = S.stages (Fin.last S.length) ∧ T.length ≤ S.length :=
  S.exists_minimal_strategy_at hvars (Fin.last S.length)

end StutteringStrategy
end ImpDichotomy.CSP.ScopedInstance
