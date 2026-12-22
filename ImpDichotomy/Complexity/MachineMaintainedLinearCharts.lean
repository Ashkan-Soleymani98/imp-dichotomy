import ImpDichotomy.Complexity.MachineLinearAffineProbes
import ImpDichotomy.Complexity.MachineCrucialFibreCoverage

/-!
# Actual anchor and direction words from a maintained mixed-prime chart

Each stack-held chart entry has a binary prime name, an explicit point word,
and an explicit list of direction words in the fixed reference's active
column order. All prime blocks may change simultaneously. The constructor
does not recompute a Gaussian chart from weakened query constraints.
-/

namespace ImpDichotomy.Complexity.MaintainedLinearChartMachine

open Turing Computability MachineComposition Algebra LinearKernelWitnessCatalogue LinearEquationDictionary

variable {D : Type} [Fintype D] [DecidableEq D] {m : ℕ}

abbrev Chart := List ℕ×List (List ℕ)
abbrev Entry := ℕ×Chart
abbrev Data := List Entry
def directionWordsEncoding := FoldMachine.listEncoding UnboundedParserMachine.natListEncoding
def chartEncoding := ProductMachine.encoding UnboundedParserMachine.natListEncoding directionWordsEncoding
def entryEncoding := ProductMachine.encoding finEncodingNatBool chartEncoding
def encoding := FoldMachine.listEncoding entryEncoding
def lookupEncoding := ProductMachine.encoding encoding finEncodingNatBool
def candidateEncoding := ProductMachine.encoding finEncodingBoolBool chartEncoding

def candidate (input : Entry×ℕ) : Bool×Chart := (decide (input.1.1=input.2),input.1.2)

noncomputable def candidateComputableInPolyTime :
    TM2ComputableInPolyTime (ProductMachine.encoding entryEncoding finEncodingNatBool) candidateEncoding candidate := by
  have he := productFirstTotalComputableInPolyTime entryEncoding finEncodingNatBool
  have hp := MachineComposition.comp he (productFirstTotalComputableInPolyTime finEncodingNatBool chartEncoding)
  have hrequested := productSecondTotalComputableInPolyTime entryEncoding finEncodingNatBool
  have htest := MachineComposition.comp (fanoutComputableInPolyTime ProductMachine.Symbol.separator hp hrequested)
    natEqualityComputableInPolyTime
  have hchart := MachineComposition.comp he (productSecondTotalComputableInPolyTime finEncodingNatBool chartEncoding)
  exact fanoutComputableInPolyTime ProductMachine.Symbol.separator htest hchart

def lookup (input : Data×ℕ) : Chart :=
  (FindFirstMachine.select Prod.fst (false,([],[]))
    (input.1.map (fun e=>candidate (e,input.2)))).2.2

noncomputable def lookupComputableInPolyTime :
    TM2ComputableInPolyTime lookupEncoding chartEncoding lookup := by
  have hm := encodedListMapWithContextComputableInPolyTime entryEncoding candidateEncoding finEncodingNatBool
    candidate candidateComputableInPolyTime
  have hs := MachineComposition.comp hm (FindFirstMachine.computableInPolyTime candidateEncoding (false,([],[])) Prod.fst
    (productFirstTotalComputableInPolyTime finEncodingBoolBool chartEncoding))
  have hp := MachineComposition.comp hs (productSecondTotalComputableInPolyTime finEncodingBoolBool candidateEncoding)
  exact MachineComposition.comp hp (productSecondTotalComputableInPolyTime finEncodingBoolBool chartEncoding)

theorem lookup_nil (p : ℕ) : lookup ([],p)=([],[]) := rfl

theorem lookup_cons (e : Entry) (data : Data) (p : ℕ) :
    lookup (e::data,p)=if e.1=p then e.2 else lookup (data,p) := by
  by_cases h : e.1=p <;> simp [lookup,candidate,FindFirstMachine.select,h]

theorem lookup_of_mem (data : Data) (e : Entry) (he : e∈data)
    (hunique : ∀a∈data,a.1=e.1 → a.2=e.2) : lookup (data,e.1)=e.2 := by
  induction data with
  | nil => cases he
  | cons a data ih =>
    rw [lookup_cons]
    by_cases ha : a.1=e.1
    · rw [if_pos ha]
      exact hunique a List.mem_cons_self ha
    · rw [if_neg ha]
      have hetail : e∈data := by
        rcases List.mem_cons.mp he with h|h
        · exact False.elim (ha (congrArg Prod.fst h.symm))
        · exact h
      exact ih hetail (fun b hb=>hunique b (List.mem_cons_of_mem a hb))

def direction (p : ℕ) (word : List ℕ) : LinearAffineProbeMachine.Probe := (true,(p,word))

noncomputable def directionComputableInPolyTime (p : ℕ) :
    TM2ComputableInPolyTime UnboundedParserMachine.natListEncoding LinearAffineProbeMachine.probeEncoding (direction p) :=
  fanoutComputableInPolyTime FoldMachine.ListSymbol.separator
    (constantEncodedComputableInPolyTime UnboundedParserMachine.natListEncoding finEncodingBoolBool true)
    (fanoutComputableInPolyTime FoldMachine.ListSymbol.separator
      (constantEncodedComputableInPolyTime UnboundedParserMachine.natListEncoding finEncodingNatBool p)
      (idComputableInPolyTime UnboundedParserMachine.natListEncoding))

def blockProbes (p : ℕ) (data : Data) : List LinearAffineProbeMachine.Probe :=
  (lookup (data,p)).2.map (direction p)

noncomputable def blockProbesComputableInPolyTime (p : ℕ) :
    TM2ComputableInPolyTime encoding LinearAffineProbeMachine.probesEncoding (blockProbes p) := by
  have hc := MachineComposition.comp (fanoutComputableInPolyTime FoldMachine.ListSymbol.separator
    (idComputableInPolyTime encoding) (constantEncodedComputableInPolyTime encoding finEncodingNatBool p)) lookupComputableInPolyTime
  have hd := MachineComposition.comp hc (productSecondTotalComputableInPolyTime
    UnboundedParserMachine.natListEncoding directionWordsEncoding)
  exact MachineComposition.comp hd (encodedListMapComputableInPolyTime UnboundedParserMachine.natListEncoding
    LinearAffineProbeMachine.probeEncoding (direction p) (directionComputableInPolyTime p))

noncomputable def functions (w : (Fin m→D)→D) (hm : 2 ≤ m) :=
  (primePalette w hm).attach.toList.map (fun q=>blockProbes q.val)

noncomputable def probes (w : (Fin m→D)→D) (hm : 2 ≤ m) (data : Data) : List LinearAffineProbeMachine.Probe :=
  LinearAffineProbeMachine.base::(EncodedFiniteFamilyMachine.run (functions w hm) data).flatten

noncomputable def probesComputableInPolyTime (w : (Fin m→D)→D) (hm : 2 ≤ m) :
    TM2ComputableInPolyTime encoding LinearAffineProbeMachine.probesEncoding (probes w hm) := by
  have hfs : ∀f∈functions w hm,Nonempty (TM2ComputableInPolyTime encoding LinearAffineProbeMachine.probesEncoding f) := by
    intro f hf
    obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hf
    exact ⟨blockProbesComputableInPolyTime q.val⟩
  have hs := EncodedFiniteFamilyMachine.computableInPolyTime encoding LinearAffineProbeMachine.probesEncoding
    .separator (functions w hm) (fun f hf=>Classical.choice (hfs f hf))
  have hflat := MachineComposition.comp hs (ListFlattenMachine.computableInPolyTime LinearAffineProbeMachine.probeEncoding)
  have hbase := constantEncodedComputableInPolyTime encoding LinearAffineProbeMachine.probesEncoding [LinearAffineProbeMachine.base]
  simpa only [Function.comp_def,probes,List.singleton_append] using MachineComposition.comp
    (fanoutComputableInPolyTime FoldMachine.ListSymbol.separator hbase hflat)
    (FoldMachine.appendComputableInPolyTime LinearAffineProbeMachine.probeEncoding)

theorem probes_eq (w : (Fin m→D)→D) (hm : 2 ≤ m) (data : Data) :
    probes w hm data=LinearAffineProbeMachine.base::((primePalette w hm).attach.toList.flatMap
      (fun q=>blockProbes q.val data)) := by
  simp only [probes,functions,EncodedFiniteFamilyMachine.run,List.map_map,Function.comp_def,List.flatMap_def]

end ImpDichotomy.Complexity.MaintainedLinearChartMachine
