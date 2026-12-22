import ImpDichotomy.Complexity.NonlinearPreprocessingCorrectness
import ImpDichotomy.CSP.SourceNineTheorems

/-! # Nonlinear-loop correctness with all source-nine hypotheses discharged

Only actual strict-smaller-instance solver correctness remains in the
semantic theorem. The existing independent TM2 certificate still requires
an actual total polynomial smaller-instance program.
-/

namespace ImpDichotomy.Complexity.NonlinearPreprocessingMachine

open Algebra Algorithm CSP.AlgebraicReductions CSP.ScopedInstance

variable {D : Type} [Fintype D] [DecidableEq D] {R n k m : ℕ}

theorem run_spec_unconditional (domain : D≃Fin k) (w : (Fin m→D)→D)
    (hw : IsSpecialWeakNearUnanimity w) (hr : 3 ≤ m)
    (P : CSP.ScopedInstance (Fin n) D) (hcard : P.BoundedArity R)
    (raw : ScopedInstanceMachine.Data (D := D)) (hraw : ScopedInstanceMachine.Represents P raw)
    (hclosed : ∀x,IsSubuniverse w (P.domains x : Set D))
    (htables : ∀c∈P.constraints,∀a : Fin m→c.scope→D,
      (∀i,a i∈c.table) → (fun x => w (fun i => a i x))∈c.table)
    (solve : ScopedInstanceMachine.Data (D := D)→Bool)
    (hIH : ∀Q : CSP.ScopedInstance (Fin n) D,∀rawQ : ScopedInstanceMachine.Data (D := D),
      Q.maxDomainSize<P.maxDomainSize → Q.BoundedArity R → (∀x,IsSubuniverse w (Q.domains x : Set D)) →
      (∀c∈Q.constraints,∀a : Fin m→c.scope→D,
        (∀i,a i∈c.table) → (fun x => w (fun i => a i x))∈c.table) →
      ScopedInstanceMachine.Represents Q rawQ → (solve rawQ=true ↔ ∃φ,φ∈Q.Solutions))
 :
    StateSpec P w (run (R := R) domain w solve raw) ∧ Halted (run (R := R) domain w solve raw) := by
  exact run_spec domain w hw (by omega) P hcard raw hraw hclosed htables solve hIH
    (earlierConnectedCoverIH_of_strict_mutual_IH hw hr)

end ImpDichotomy.Complexity.NonlinearPreprocessingMachine
