import ImpDichotomy.Complexity.MachineListOperations
import ImpDichotomy.Complexity.MachineConstantWord
import ImpDichotomy.Complexity.MachineFanout

/-! # Actual evaluation of a fixed finite family of encoded functions -/

namespace ImpDichotomy.Complexity.EncodedFiniteFamilyMachine

open Turing Computability MachineComposition

variable {A B : Type}

def run (fs : List (A → B)) (a : A) : List B := fs.map (fun f => f a)

noncomputable def computableInPolyTime (ea : FinEncoding A) (eb : FinEncoding B) (blank : ea.Γ) :
    (fs : List (A → B)) → (∀ f∈fs,TM2ComputableInPolyTime ea eb f) →
      TM2ComputableInPolyTime ea (FoldMachine.listEncoding eb) (run fs)
  | [],_ => constantEncodedComputableInPolyTime ea (FoldMachine.listEncoding eb) []
  | f::fs,hfs => by
    have hf:=MachineComposition.comp (hfs f List.mem_cons_self) (FoldMachine.singletonComputableInPolyTime eb)
    have ht:=computableInPolyTime ea eb blank fs (fun g hg => hfs g (List.mem_cons_of_mem _ hg))
    simpa only [Function.comp_def,run,List.map_cons,List.singleton_append] using MachineComposition.comp
      (fanoutComputableInPolyTime blank hf ht) (FoldMachine.appendComputableInPolyTime eb)

end ImpDichotomy.Complexity.EncodedFiniteFamilyMachine
