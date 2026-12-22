import ImpDichotomy.Complexity.MachineConditional
import ImpDichotomy.Complexity.MachineNatEquality
import ImpDichotomy.Complexity.MachineConstantWord

/-! # Actual branching among a fixed finite family of encoded subroutines

The dispatch limit is fixed program data. The varying natural selector is
binary stack data and is compared with each fixed branch tag by an actual
machine. Each branch has its actual execution certificate; no value-sized
selector loop or unit-cost function application occurs.
-/

namespace ImpDichotomy.Complexity.FiniteNatDispatchMachine

open Turing Computability MachineComposition

variable {A B : Type}

def select (read : A → ℕ) (f : ℕ → A → B) (fallback : B) : ℕ → A → B
  | 0,x => if read x=0 then f 0 x else fallback
  | d+1,x => if read x=d+1 then f (d+1) x else select read f fallback d x

noncomputable def computableInPolyTime (ea : FinEncoding A) (eb : FinEncoding B) (blank : ea.Γ)
    (read : A → ℕ) (hread : TM2ComputableInPolyTime ea finEncodingNatBool read)
    (f : ℕ → A → B) (fallback : B)
    (hf : ∀ j, TM2ComputableInPolyTime ea eb (f j)) : (d : ℕ) →
      TM2ComputableInPolyTime ea eb (select read f fallback d)
  | 0 => by
    have hn := constantEncodedComputableInPolyTime ea finEncodingNatBool 0
    have ht := MachineComposition.comp (fanoutComputableInPolyTime blank hread hn) natEqualityComputableInPolyTime
    simpa only [Function.comp_def,select,decide_eq_true_eq] using
      ConditionalMachine.branchComputableInPolyTime ea eb blank ht (hf 0)
        (constantEncodedComputableInPolyTime ea eb fallback)
  | d+1 => by
    have hn := constantEncodedComputableInPolyTime ea finEncodingNatBool (d+1)
    have ht := MachineComposition.comp (fanoutComputableInPolyTime blank hread hn) natEqualityComputableInPolyTime
    simpa only [Function.comp_def,select,decide_eq_true_eq] using
      ConditionalMachine.branchComputableInPolyTime ea eb blank ht (hf (d+1))
        (computableInPolyTime ea eb blank read hread f fallback hf d)

theorem select_of_le (read : A → ℕ) (f : ℕ → A → B) (fallback : B) (d : ℕ)
    (x : A) (h:read x≤d) : select read f fallback d x=f (read x) x := by
  induction d with
  | zero =>
    have hz : read x=0 := by omega
    simp only [select,hz,ite_true]
  | succ d ih =>
    by_cases he : read x=d+1
    · simp only [select,he,ite_true]
    · rw [select,if_neg he]
      exact ih (by omega)

end ImpDichotomy.Complexity.FiniteNatDispatchMachine
