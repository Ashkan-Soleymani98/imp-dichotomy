import ImpDichotomy.Complexity.MachineFiniteReachableAlphabet

/-! # Exact bounded padded simulation of the actual verifier machines

An actual finite-time execution ending at a halting configuration agrees
with the fixed-length padded run at every larger declared time bound.
The bound and the original machine execution certificate remain literal.
-/

namespace ImpDichotomy.Complexity.FiniteReachableAlphabet

open Turing

theorem bind_iterate_none {A : Type} (f : A → Option A) (n : ℕ) :
    ((fun x : Option A => x.bind f)^[n]) none = none := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply', ih]; rfl

theorem padded_iterate_eq_of_bind {A : Type} (f : A → Option A) (n : ℕ) (a b : A)
    (h : ((fun x : Option A => x.bind f)^[n]) (some a) = some b) :
    ((fun x => (f x).getD x)^[n]) a = b := by
  induction n generalizing a with
  | zero => exact Option.some.inj h
  | succ n ih =>
    rw [Function.iterate_succ_apply] at h
    cases hf : f a with
    | none =>
        simp only [Option.bind_some, hf, bind_iterate_none] at h
        exact False.elim (Option.noConfusion h)
    | some a' =>
        have hn : ((fun x : Option A => x.bind f)^[n]) (some a') = some b := by
          simpa only [Option.bind_some, hf] using h
        rw [Function.iterate_succ_apply]
        simpa only [hf, Option.getD_some] using ih a' hn

theorem run_eq_of_evals (tm : FinTM2) {a b : tm.Cfg} (h : EvalsTo tm.step a (some b)) :
    run tm h.steps a = b :=
  padded_iterate_eq_of_bind tm.step h.steps a b h.evals_in_steps

theorem run_eq_of_time (tm : FinTM2) {a b : tm.Cfg} {bound : ℕ}
    (h : EvalsToInTime tm.step a (some b) bound) (hb : tm.step b = none) :
    run tm bound a = b := by
  have hs : run tm h.steps a = b := run_eq_of_evals tm h.toEvalsTo
  have hbound : bound = (bound - h.steps) + h.steps := (Nat.sub_add_cancel h.steps_le_m).symm
  rw [hbound, run, Function.iterate_add_apply]
  change run tm (bound - h.steps) (run tm h.steps a) = b
  rw [hs, run_of_halt tm _ b hb]

theorem outputsInTime_padded_run (tm : FinTM2) (input : List (tm.Γ tm.k₀))
    (output : List (tm.Γ tm.k₁)) (bound : ℕ) (h : TM2OutputsInTime tm input (some output) bound) :
    run tm bound (initList tm input) = haltList tm output :=
  run_eq_of_time tm h rfl

end ImpDichotomy.Complexity.FiniteReachableAlphabet
