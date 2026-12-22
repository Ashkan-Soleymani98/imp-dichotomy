import ImpDichotomy.Complexity.MachinePrimePaletteGaussian
import ImpDichotomy.Complexity.LinearEquationPrimePalette

/-!
# Actual polynomial-time feasibility of the literal linear-kernel quotient

The complete program writes the checked sparse equation system, retains the
declared-domain guard, and runs genuine finite-field Gaussian elimination
for each member of its fixed prime palette. Its correctness is exactly
quotient solvability, with no lifting assertion about the original CSP.
-/

namespace ImpDichotomy.Complexity.LinearQuotientFeasibilityMachine

open Turing Computability MachineComposition Algebra CSP
open LinearEquationDictionary IndexedPrimeEquationMachine

variable {D : Type} [Fintype D] [DecidableEq D] {m n R : ℕ}

noncomputable def gaussian (w : (Fin m → D) → D) (hm : 2 ≤ m) (data : Output) : Bool :=
  PrimePaletteGaussianMachine.run (primePalette w hm) (fun p hp => primePalette_primes w hm hp) data

noncomputable def gaussianComputableInPolyTime (w : (Fin m → D) → D) (hm : 2 ≤ m) :
    TM2ComputableInPolyTime outputEncoding finEncodingBoolBool (gaussian w hm) :=
  PrimePaletteGaussianMachine.computableInPolyTime _ _

noncomputable def decide (w : (Fin m → D) → D) (hm : 2 ≤ m) (R : ℕ)
    (raw : ScopedInstanceMachine.Data (D := D)) : Bool :=
  let out:=program w hm R raw
  out.1 && gaussian w hm out.2

noncomputable def computableInPolyTime (w : (Fin m → D) → D) (hm : 2 ≤ m) (R : ℕ) :
    TM2ComputableInPolyTime (ScopedInstanceMachine.encoding (D := D)) finEncodingBoolBool (decide w hm R) := by
  have hflag:=productFirstTotalComputableInPolyTime finEncodingBoolBool outputEncoding
  have hout:=productSecondTotalComputableInPolyTime finEncodingBoolBool outputEncoding
  have hg:=MachineComposition.comp hout (gaussianComputableInPolyTime w hm)
  have hpost:=MachineComposition.comp
    (fanoutComputableInPolyTime ProductMachine.Symbol.separator hflag hg) BooleanListMachine.andComputableInPolyTime
  exact MachineComposition.comp (programComputableInPolyTime w hm R) hpost

theorem gaussian_correct_of_feasible (w : (Fin m → D) → D) (hm : 2 ≤ m)
    (P : CSP.ScopedInstance (Fin n) D) (hclosed : ∀ x,IsSubuniverse w (P.domains x : Set D))
    (hbound : P.BoundedArity R) (raw : ScopedInstanceMachine.Data (D := D))
    (hraw : ScopedInstanceMachine.Represents P raw) (hfeasible : (program w hm R raw).1=true) :
    gaussian w hm (program w hm R raw).2=true ↔
      ∃ values : ∀ p : ℕ,ℕ → ZMod p,∀ e∈(program w hm R raw).2.2,e.Holds values := by
  have hne : P.NonemptyDomains := (feasible_represents P raw hraw).mp hfeasible
  have hv:=program_valid w hm P hclosed hne hbound raw hraw
  exact PrimePaletteGaussianMachine.correct (primePalette w hm) _ (program w hm R raw).2
    (program_columns_nodup w hm P raw hraw)
    (fun e he => program_primes w hm raw e he)
    (fun e he t ht => ((hv e he).2.2 t ht).1)

theorem decide_eq_true_iff (w : (Fin m → D) → D) (hm : 2 ≤ m)
    (P : CSP.ScopedInstance (Fin n) D) (hclosed : ∀ x,IsSubuniverse w (P.domains x : Set D))
    (hbound : P.BoundedArity R)
    (htables : ∀ c∈P.constraints,∀ a : Fin m → c.scope → D,
      (∀ i,a i∈c.table) → (fun x => w (fun i => a i x))∈c.table)
    (raw : ScopedInstanceMachine.Data (D := D)) (hraw : ScopedInstanceMachine.Represents P raw) :
    decide w hm R raw=true ↔ (LinearQuotientMachine.quotientInstance w P).Solutions.Nonempty := by
  rw [decide,Bool.and_eq_true]
  constructor
  · rintro ⟨hf,hg⟩
    exact (program_correct w hm P hclosed hbound htables raw hraw).mpr
      ⟨hf,(gaussian_correct_of_feasible w hm P hclosed hbound raw hraw hf).mp hg⟩
  · intro hsat
    obtain ⟨hf,hvalues⟩:=(program_correct w hm P hclosed hbound htables raw hraw).mp hsat
    exact ⟨hf,(gaussian_correct_of_feasible w hm P hclosed hbound raw hraw hf).mpr hvalues⟩

theorem polynomialTime (w : (Fin m → D) → D) (hm : 2 ≤ m) (R : ℕ) :
    Nonempty (TM2ComputableInPolyTime (ScopedInstanceMachine.encoding (D := D)) finEncodingBoolBool (decide w hm R)) :=
  ⟨computableInPolyTime w hm R⟩

end ImpDichotomy.Complexity.LinearQuotientFeasibilityMachine
