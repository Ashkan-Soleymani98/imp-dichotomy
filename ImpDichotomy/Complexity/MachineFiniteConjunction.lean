import ImpDichotomy.Complexity.MachineBooleanLists
import ImpDichotomy.Complexity.MachineClosure
import ImpDichotomy.Complexity.MachineFanout

/-! # Actual finite conjunction of binary deciders

The finite family is fixed program data. Each component has its actual TM2
execution certificate, and checked fanout/composition with Boolean conjunction
constructs the complete decider. The empty family returns true.
-/

namespace ImpDichotomy.Complexity.FiniteConjunctionMachine

open Turing Computability MachineComposition

def run : List (Bits → Bool) → Bits → Bool
  | [],_ => true
  | f::fs,bits => f bits && run fs bits

noncomputable def computableInPolyTime : (fs : List (Bits → Bool)) →
    (∀ f∈fs,TM2ComputableInPolyTime bitsEncoding finEncodingBoolBool f) →
      TM2ComputableInPolyTime bitsEncoding finEncodingBoolBool (run fs)
  | [],_ => constantBooleanComputableInPolyTime true
  | f::fs,hfs => by
    have hf := hfs f List.mem_cons_self
    have ht := computableInPolyTime fs (fun g hg => hfs g (List.mem_cons_of_mem _ hg))
    simpa only [Function.comp_def,run] using MachineComposition.comp
      (fanoutComputableInPolyTime false hf ht) BooleanListMachine.andComputableInPolyTime

theorem run_eq_true_iff (fs : List (Bits → Bool)) (bits : Bits) :
    run fs bits=true ↔ ∀ f∈fs,f bits=true := by
  induction fs with
  | nil => simp [run]
  | cons f fs ih => simp only [run,Bool.and_eq_true,ih,List.forall_mem_cons]

end FiniteConjunctionMachine

theorem InP.finiteForall {I : Type} [Fintype I] (L : I → DecisionLanguage) (hL : ∀ i,InP (L i)) :
    InP {bits | ∀ i,bits ∈ L i} := by
  classical
  choose decider htime hcorrect using hL
  let indices : List I := (Finset.univ : Finset I).toList
  let fs := indices.map decider
  have hfs : ∀ f∈fs,Nonempty (Turing.TM2ComputableInPolyTime bitsEncoding Computability.finEncodingBoolBool f) := by
    intro f hf
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hf
    exact htime i
  refine ⟨FiniteConjunctionMachine.run fs,⟨FiniteConjunctionMachine.computableInPolyTime fs (fun f hf => Classical.choice (hfs f hf))⟩,?_⟩
  intro bits
  rw [FiniteConjunctionMachine.run_eq_true_iff]
  constructor
  · intro h i
    exact (hcorrect i bits).mp (h (decider i) (List.mem_map.mpr ⟨i,by simp [indices],rfl⟩))
  · intro h f hf
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hf
    exact (hcorrect i bits).mpr (h i)

end ImpDichotomy.Complexity
