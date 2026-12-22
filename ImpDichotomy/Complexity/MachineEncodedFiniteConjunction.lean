import ImpDichotomy.Complexity.MachineBooleanLists
import ImpDichotomy.Complexity.MachineFanout
import ImpDichotomy.Complexity.MachineConstantWord

/-! # Actual finite conjunction on an arbitrary explicit encoding -/

namespace ImpDichotomy.Complexity.EncodedFiniteConjunctionMachine

open Turing Computability MachineComposition

variable {A : Type}

def run : List (A → Bool) → A → Bool
  | [],_ => true
  | f::fs,a => f a && run fs a

noncomputable def computableInPolyTime (ea : FinEncoding A) (blank : ea.Γ) :
    (fs : List (A → Bool)) → (∀ f∈fs,TM2ComputableInPolyTime ea finEncodingBoolBool f) →
      TM2ComputableInPolyTime ea finEncodingBoolBool (run fs)
  | [],_ => constantEncodedComputableInPolyTime ea finEncodingBoolBool true
  | f::fs,hfs => by
    have hf:=hfs f List.mem_cons_self
    have ht:=computableInPolyTime ea blank fs (fun g hg => hfs g (List.mem_cons_of_mem _ hg))
    simpa only [Function.comp_def,run] using MachineComposition.comp
      (fanoutComputableInPolyTime blank hf ht) BooleanListMachine.andComputableInPolyTime

theorem run_eq_true_iff (fs : List (A → Bool)) (a : A) :
    run fs a=true ↔ ∀ f∈fs,f a=true := by
  induction fs with
  | nil => simp [run]
  | cons f fs ih => simp only [run,Bool.and_eq_true,ih,List.forall_mem_cons]

end ImpDichotomy.Complexity.EncodedFiniteConjunctionMachine
