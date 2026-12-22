import ImpDichotomy.Complexity.MachineMixedPrimeAffineOutputs
import ImpDichotomy.Complexity.MachineLinearQuotientFeasibility

/-!
# Actual guarded affine output for all prime blocks of the quotient equations

The block bases describe the declared padded field-coordinate spaces. No
independence statement is made after discarding unused coordinates or
lifting through the original CSP's quotient map.
-/

namespace ImpDichotomy.Complexity.LinearQuotientAffineOutputMachine

open Turing Computability MachineComposition Algebra CSP LinearEquationDictionary IndexedPrimeEquationMachine

variable {D : Type} [Fintype D] [DecidableEq D] {m n R : ℕ}

noncomputable def mixed (w : (Fin m → D) → D) (hm : 2 ≤ m) : Output → Bool × List MixedPrimeAffineOutputMachine.Block :=
  MixedPrimeAffineOutputMachine.run (primePalette w hm) (fun p hp => primePalette_primes w hm hp)

noncomputable def mixedComputableInPolyTime (w : (Fin m → D) → D) (hm : 2 ≤ m) :
    TM2ComputableInPolyTime outputEncoding MixedPrimeAffineOutputMachine.resultEncoding (mixed w hm) :=
  MixedPrimeAffineOutputMachine.computableInPolyTime _ _

noncomputable def run (w : (Fin m → D) → D) (hm : 2 ≤ m) (R : ℕ)
    (raw : ScopedInstanceMachine.Data (D := D)) : Bool × List MixedPrimeAffineOutputMachine.Block :=
  let written:=program w hm R raw
  let answer:=mixed w hm written.2
  (written.1 && answer.1,answer.2)

noncomputable def computableInPolyTime (w : (Fin m → D) → D) (hm : 2 ≤ m) (R : ℕ) :
    TM2ComputableInPolyTime (ScopedInstanceMachine.encoding (D := D)) MixedPrimeAffineOutputMachine.resultEncoding (run w hm R) := by
  have hf:=productFirstTotalComputableInPolyTime finEncodingBoolBool outputEncoding
  have hd:=productSecondTotalComputableInPolyTime finEncodingBoolBool outputEncoding
  have hmixed:=MachineComposition.comp hd (mixedComputableInPolyTime w hm)
  have hflag:=MachineComposition.comp hmixed (productFirstTotalComputableInPolyTime finEncodingBoolBool MixedPrimeAffineOutputMachine.blocksEncoding)
  have hblocks:=MachineComposition.comp hmixed (productSecondTotalComputableInPolyTime finEncodingBoolBool MixedPrimeAffineOutputMachine.blocksEncoding)
  have hguard:=MachineComposition.comp (fanoutComputableInPolyTime ProductMachine.Symbol.separator hf hflag) BooleanListMachine.andComputableInPolyTime
  have hpost:=fanoutComputableInPolyTime ProductMachine.Symbol.separator hguard hblocks
  exact MachineComposition.comp (programComputableInPolyTime w hm R) hpost

theorem success_iff (w : (Fin m → D) → D) (hm : 2 ≤ m)
    (P : CSP.ScopedInstance (Fin n) D) (hclosed : ∀ x,IsSubuniverse w (P.domains x : Set D))
    (hbound : P.BoundedArity R)
    (htables : ∀ c∈P.constraints,∀ a : Fin m → c.scope → D,
      (∀ i,a i∈c.table) → (fun x => w (fun i => a i x))∈c.table)
    (raw : ScopedInstanceMachine.Data (D := D)) (hraw : ScopedInstanceMachine.Represents P raw) :
    (run w hm R raw).1=true ↔ (LinearQuotientMachine.quotientInstance w P).Solutions.Nonempty :=
  LinearQuotientFeasibilityMachine.decide_eq_true_iff w hm P hclosed hbound htables raw hraw

theorem block_count (w : (Fin m → D) → D) (hm : 2 ≤ m)
    (raw : ScopedInstanceMachine.Data (D := D)) : (run w hm R raw).2.length=(primePalette w hm).card :=
  MixedPrimeAffineOutputMachine.blocks_length _ _ _

theorem block_mem (w : (Fin m → D) → D) (hm : 2 ≤ m)
    (raw : ScopedInstanceMachine.Data (D := D)) (q : primePalette w hm) :
    MixedPrimeAffineOutputMachine.block (primePalette w hm) (fun p hp => primePalette_primes w hm hp)
      q (program w hm R raw).2∈(run w hm R raw).2 :=
  MixedPrimeAffineOutputMachine.block_mem _ _ _ q

theorem block_spec (w : (Fin m → D) → D) (hm : 2 ≤ m)
    (raw : ScopedInstanceMachine.Data (D := D)) (q : primePalette w hm) :
    letI : Fact q.val.Prime := ⟨primePalette_primes w hm q.property⟩
    FiniteFieldBasisMachine.AffineOutputSpec
      ((PrimeSparseMatrixMachine.equations q.val (program w hm R raw).2).map
        (PrimeSparseMatrixMachine.vectorEquation q.val (program w hm R raw).2.1))
      (PrimeAffineOutputMachine.decodeOutput q.val
        (MixedPrimeAffineOutputMachine.block (primePalette w hm) (fun p hp => primePalette_primes w hm hp)
          q (program w hm R raw).2).2) :=
  MixedPrimeAffineOutputMachine.block_spec _ _ _ q

theorem polynomialTime (w : (Fin m → D) → D) (hm : 2 ≤ m) (R : ℕ) :
    Nonempty (TM2ComputableInPolyTime (ScopedInstanceMachine.encoding (D := D)) MixedPrimeAffineOutputMachine.resultEncoding (run w hm R)) :=
  ⟨computableInPolyTime w hm R⟩

end ImpDichotomy.Complexity.LinearQuotientAffineOutputMachine
