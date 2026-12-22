import ImpDichotomy.Complexity.MachineTableauCSP

/-!
# Acceptance of genuine finite verifier tableaux

Checking one cell in the last row suffices: actual polynomial-time
verifiers end in the certified cleaned halting configuration. Local
tableau correctness and the primitive overhead proof identify that row
with the actual verifier's Boolean output.
-/

namespace ImpDichotomy.Complexity.TM2Micro

open Turing

def Tableau.Accepts (tm : FinTM2) {H T : ℕ} (output : tm.Γ tm.k₁)
    (P : Tableau tm.Γ tm.Λ tm.σ H T) : Prop :=
  P.column (Fin.last T) 0 tm.k₁ = some output

theorem tableau_accepts_iff_output (tm : FinTM2) (input : List (tm.Γ tm.k₀))
    (out : tm.Γ tm.k₁) (bound H : ℕ)
    (h : TM2OutputsInTime tm input (some [out]) bound)
    (hheight : ∀ k, ((initList tm input).stk k).length + bound * overhead tm ≤ H)
    (P : Tableau tm.Γ tm.Λ tm.σ H (bound * overhead tm))
    (hinit : P.Initial (embed tm.m (initList tm input))) (hwell : P.WellFormed tm.m)
    (accept : tm.Γ tm.k₁) : P.Accepts tm accept ↔ out = accept := by
  have hlast := (P.encodes_run tm.m (embed tm.m (initList tm input)) hheight hinit hwell (Fin.last _)).2 0
  change P.column (Fin.last _) 0 = cells (run tm.m (bound * overhead tm) (embed tm.m (initList tm input))).stk 0 at hlast
  rw [outputsInTime_micro_run tm input [out] bound h] at hlast
  unfold Tableau.Accepts
  rw [hlast]
  simp [cells,embed,haltList]

theorem tableau_accepts_iff_bool (tm : FinTM2) (input : List (tm.Γ tm.k₀))
    (outputAlphabet : tm.Γ tm.k₁ ≃ Bool) (out : Bool) (bound H : ℕ)
    (h : TM2OutputsInTime tm input (some [outputAlphabet.symm out]) bound)
    (hheight : ∀ k, ((initList tm input).stk k).length + bound * overhead tm ≤ H)
    (P : Tableau tm.Γ tm.Λ tm.σ H (bound * overhead tm))
    (hinit : P.Initial (embed tm.m (initList tm input))) (hwell : P.WellFormed tm.m) :
    P.Accepts tm (outputAlphabet.symm true) ↔ out = true := by
  rw [tableau_accepts_iff_output tm input _ bound H h hheight P hinit hwell]
  exact outputAlphabet.symm.injective.eq_iff

theorem exists_accepted_finite_tableau_iff (tm : FinTM2) (input : List (tm.Γ tm.k₀))
    (outputAlphabet : tm.Γ tm.k₁ ≃ Bool) (out : Bool) (bound H : ℕ)
    (h : TM2OutputsInTime tm input (some [outputAlphabet.symm out]) bound)
    (hheight : ∀ k, ((initList tm input).stk k).length + bound * overhead tm ≤ H) :
    (∃ P : FiniteTableau tm H (bound * overhead tm),
      (P.unpack tm).Initial (embed tm.m (initList tm input)) ∧ (P.unpack tm).WellFormed tm.m ∧
        (P.unpack tm).Accepts tm (outputAlphabet.symm true)) ↔ out = true := by
  constructor
  · rintro ⟨P,hinit,hwell,haccept⟩
    exact (tableau_accepts_iff_bool tm input outputAlphabet out bound H h hheight (P.unpack tm) hinit hwell).mp haccept
  · intro hout
    let P := finiteTrajectory tm input H (bound * overhead tm)
    have hinit : (P.unpack tm).Initial (embed tm.m (initList tm input)) := by
      rw [finiteTrajectory_unpack]
      exact trajectory_initial _ _ _ _
    have hwell : (P.unpack tm).WellFormed tm.m := by
      rw [finiteTrajectory_unpack]
      exact trajectory_wellFormed _ _ hheight
    exact ⟨P,hinit,hwell,
      (tableau_accepts_iff_bool tm input outputAlphabet out bound H h hheight (P.unpack tm) hinit hwell).mpr hout⟩

end ImpDichotomy.Complexity.TM2Micro
