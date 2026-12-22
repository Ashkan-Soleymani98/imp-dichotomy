import ImpDichotomy.Complexity.NonlinearDomainCatalogue
import ImpDichotomy.Complexity.MachineFindFirst
import ImpDichotomy.Complexity.ScopedDomainUpdateCorrectness

/-!
# Actual globally prioritized nonlinear domain steps

The fixed finite catalogue is compiled as a finite-word dictionary.
Declared names and their binary indices remain stack data. Each kind
uses the first declared name with a proper catalogue choice; a global
binary-absorber pass precedes the center pass, which precedes the PC
pass. A successful step replaces precisely the selected domain letter.
All scopes, constraint tables, declaration names and inactive slots are
retained. Failure returns the original data.
-/

namespace ImpDichotomy.Complexity.NonlinearDomainStepMachine

open Turing Computability MachineComposition

variable {D : Type} [Fintype D] [DecidableEq D] {r : ℕ}

abbrev Kind := NonlinearDomainCatalogue.Kind
abbrev Selected := Bool×(ℕ×Finset D)
def selectedEncoding := ProductMachine.encoding finEncodingBoolBool
  (ProductMachine.encoding finEncodingNatBool (DomainTableMachine.elementEncoding (D := D)))
def choiceEncoding := ProductMachine.encoding finEncodingBoolBool (DomainTableMachine.elementEncoding (D := D))
abbrev Decision := Bool×(Kind×(ℕ×Finset D))
def decisionEncoding := ProductMachine.encoding finEncodingBoolBool
  (ProductMachine.encoding (singletonEncoding Kind)
    (ProductMachine.encoding finEncodingNatBool (DomainTableMachine.elementEncoding (D := D))))

noncomputable def entry (w : (Fin r→D)→D) (kind : Kind)
    (data : ℕ×List (Finset D)) : Selected (D := D) :=
  let chosen := NonlinearDomainCatalogue.choice w kind (DomainTableMachine.lookup data)
  (chosen.1,(data.1,chosen.2))

noncomputable def entryComputableInPolyTime (w : (Fin r→D)→D) (kind : Kind) :
    TM2ComputableInPolyTime
      (ProductMachine.encoding finEncodingNatBool (DomainTableMachine.encoding (D := D)))
      (selectedEncoding (D := D)) (entry w kind) := by
  have hx := productFirstTotalComputableInPolyTime finEncodingNatBool (DomainTableMachine.encoding (D := D))
  have hs := MachineComposition.comp (DomainTableMachine.lookupComputableInPolyTime (D := D))
    (finiteInputFunctionComputableInPolyTime (choiceEncoding (D := D)) .separator
      (NonlinearDomainCatalogue.choice w kind))
  have hf := MachineComposition.comp hs
    (productFirstTotalComputableInPolyTime finEncodingBoolBool (DomainTableMachine.elementEncoding (D := D)))
  have hv := MachineComposition.comp hs
    (productSecondTotalComputableInPolyTime finEncodingBoolBool (DomainTableMachine.elementEncoding (D := D)))
  exact fanoutComputableInPolyTime ProductMachine.Symbol.separator hf
    (fanoutComputableInPolyTime ProductMachine.Symbol.separator hx hv)

noncomputable def choices (w : (Fin r→D)→D) (kind : Kind)
    (data : List ℕ×List (Finset D)) : List (Selected (D := D)) :=
  data.1.map (fun x => entry w kind (x,data.2))

noncomputable def choicesComputableInPolyTime (w : (Fin r→D)→D) (kind : Kind) :
    TM2ComputableInPolyTime
      (ProductMachine.encoding FiniteSupportMachine.encoding (DomainTableMachine.encoding (D := D)))
      (FoldMachine.listEncoding (selectedEncoding (D := D))) (choices w kind) :=
  encodedListMapWithContextComputableInPolyTime finEncodingNatBool (selectedEncoding (D := D))
    (DomainTableMachine.encoding (D := D)) (entry w kind) (entryComputableInPolyTime w kind)

noncomputable def select (w : (Fin r→D)→D) (kind : Kind)
    (data : List ℕ×List (Finset D)) : Selected (D := D) :=
  (FindFirstMachine.select Prod.fst (false,(0,∅)) (choices w kind data)).2

noncomputable def selectComputableInPolyTime (w : (Fin r→D)→D) (kind : Kind) :
    TM2ComputableInPolyTime
      (ProductMachine.encoding FiniteSupportMachine.encoding (DomainTableMachine.encoding (D := D)))
      (selectedEncoding (D := D)) (select w kind) := by
  have hp := productFirstTotalComputableInPolyTime finEncodingBoolBool
    (ProductMachine.encoding finEncodingNatBool (DomainTableMachine.elementEncoding (D := D)))
  have hs := MachineComposition.comp (choicesComputableInPolyTime w kind)
    (FindFirstMachine.computableInPolyTime (selectedEncoding (D := D)) (false,(0,∅)) Prod.fst hp)
  exact MachineComposition.comp hs
    (productSecondTotalComputableInPolyTime finEncodingBoolBool (selectedEncoding (D := D)))

def tag (kind : Kind) (selected : Selected (D := D)) : Decision (D := D) :=
  (selected.1,(kind,selected.2))

noncomputable def tagComputableInPolyTime (kind : Kind) :
    TM2ComputableInPolyTime (selectedEncoding (D := D)) (decisionEncoding (D := D)) (tag kind) := by
  have hf := productFirstTotalComputableInPolyTime finEncodingBoolBool
    (ProductMachine.encoding finEncodingNatBool (DomainTableMachine.elementEncoding (D := D)))
  have hv := productSecondTotalComputableInPolyTime finEncodingBoolBool
    (ProductMachine.encoding finEncodingNatBool (DomainTableMachine.elementEncoding (D := D)))
  have hk := constantEncodedComputableInPolyTime (selectedEncoding (D := D)) (singletonEncoding Kind) kind
  exact fanoutComputableInPolyTime ProductMachine.Symbol.separator hf
    (fanoutComputableInPolyTime ProductMachine.Symbol.separator hk hv)

noncomputable def decision (w : (Fin r→D)→D)
    (data : List ℕ×List (Finset D)) : Decision (D := D) :=
  if (select w 0 data).1 then tag 0 (select w 0 data)
  else if (select w 1 data).1 then tag 1 (select w 1 data)
  else tag 2 (select w 2 data)

noncomputable def decisionComputableInPolyTime (w : (Fin r→D)→D) :
    TM2ComputableInPolyTime
      (ProductMachine.encoding FiniteSupportMachine.encoding (DomainTableMachine.encoding (D := D)))
      (decisionEncoding (D := D)) (decision w) := by
  let ein := ProductMachine.encoding FiniteSupportMachine.encoding (DomainTableMachine.encoding (D := D))
  have hflag := productFirstTotalComputableInPolyTime finEncodingBoolBool
    (ProductMachine.encoding finEncodingNatBool (DomainTableMachine.elementEncoding (D := D)))
  have h0 := selectComputableInPolyTime w 0
  have h1 := selectComputableInPolyTime w 1
  have h2 := selectComputableInPolyTime w 2
  have htag0 := MachineComposition.comp h0 (tagComputableInPolyTime (D := D) 0)
  have htag1 := MachineComposition.comp h1 (tagComputableInPolyTime (D := D) 1)
  have htag2 := MachineComposition.comp h2 (tagComputableInPolyTime (D := D) 2)
  have hrest := ConditionalMachine.branchComputableInPolyTime ein (decisionEncoding (D := D)) .separator
    (MachineComposition.comp h1 hflag) htag1 htag2
  exact ConditionalMachine.branchComputableInPolyTime ein (decisionEncoding (D := D)) .separator
    (MachineComposition.comp h0 hflag) htag0 hrest

def context (raw : ScopedInstanceMachine.Data (D := D)) : List ℕ×List (Finset D) :=
  (raw.1,raw.2.1)

noncomputable def contextComputableInPolyTime :
    TM2ComputableInPolyTime (ScopedInstanceMachine.encoding (D := D))
      (ProductMachine.encoding FiniteSupportMachine.encoding (DomainTableMachine.encoding (D := D))) context := by
  have hv := productFirstTotalComputableInPolyTime FiniteSupportMachine.encoding
    (ProductMachine.encoding (DomainTableMachine.encoding (D := D)) (PartitionEdgeMachine.constraintsEncoding (D := D)))
  have ht := productSecondTotalComputableInPolyTime FiniteSupportMachine.encoding
    (ProductMachine.encoding (DomainTableMachine.encoding (D := D)) (PartitionEdgeMachine.constraintsEncoding (D := D)))
  have hd := MachineComposition.comp ht (productFirstTotalComputableInPolyTime (DomainTableMachine.encoding (D := D))
    (PartitionEdgeMachine.constraintsEncoding (D := D)))
  exact fanoutComputableInPolyTime ProductMachine.Symbol.separator hv hd

def applyDecision (data : ScopedInstanceMachine.Data (D := D)×Decision (D := D)) :
    ScopedInstanceMachine.Data (D := D) :=
  if data.2.1 then ScopedDomainUpdateMachine.update (data.1,data.2.2.2) else data.1

noncomputable def applyDecisionComputableInPolyTime :
    TM2ComputableInPolyTime
      (ProductMachine.encoding (ScopedInstanceMachine.encoding (D := D)) (decisionEncoding (D := D)))
      (ScopedInstanceMachine.encoding (D := D)) applyDecision := by
  let eu := ProductMachine.encoding finEncodingNatBool (DomainTableMachine.elementEncoding (D := D))
  let et := ProductMachine.encoding (singletonEncoding Kind) eu
  let er := decisionEncoding (D := D)
  let ein := ProductMachine.encoding (ScopedInstanceMachine.encoding (D := D)) er
  have hr := productFirstTotalComputableInPolyTime (ScopedInstanceMachine.encoding (D := D)) er
  have hd := productSecondTotalComputableInPolyTime (ScopedInstanceMachine.encoding (D := D)) er
  have hf := MachineComposition.comp hd (productFirstTotalComputableInPolyTime finEncodingBoolBool et)
  have ht := MachineComposition.comp hd (productSecondTotalComputableInPolyTime finEncodingBoolBool et)
  have hu := MachineComposition.comp ht (productSecondTotalComputableInPolyTime (singletonEncoding Kind) eu)
  have hy := MachineComposition.comp (fanoutComputableInPolyTime ProductMachine.Symbol.separator hr hu)
    (ScopedDomainUpdateMachine.computableInPolyTime (D := D))
  exact ConditionalMachine.branchComputableInPolyTime ein (ScopedInstanceMachine.encoding (D := D)) .separator hf hy hr

abbrev Result := Decision (D := D)×ScopedInstanceMachine.Data (D := D)
def resultEncoding := ProductMachine.encoding (decisionEncoding (D := D)) (ScopedInstanceMachine.encoding (D := D))

noncomputable def run (w : (Fin r→D)→D) (raw : ScopedInstanceMachine.Data (D := D)) : Result (D := D) :=
  let chosen := decision w (context raw)
  (chosen,applyDecision (raw,chosen))

noncomputable def computableInPolyTime (w : (Fin r→D)→D) :
    TM2ComputableInPolyTime (ScopedInstanceMachine.encoding (D := D))
      (resultEncoding (D := D)) (run w) := by
  have hc := MachineComposition.comp (contextComputableInPolyTime (D := D)) (decisionComputableInPolyTime w)
  have hr := idComputableInPolyTime (ScopedInstanceMachine.encoding (D := D))
  have ho := MachineComposition.comp (fanoutComputableInPolyTime ProductMachine.Symbol.separator hr hc)
    (applyDecisionComputableInPolyTime (D := D))
  exact fanoutComputableInPolyTime ProductMachine.Symbol.separator hc ho

@[simp] theorem run_declarations (w : (Fin r→D)→D) (raw : ScopedInstanceMachine.Data (D := D)) :
    (run w raw).2.1=raw.1 := by
  dsimp only [run,applyDecision]
  split_ifs <;> rfl

@[simp] theorem run_constraints (w : (Fin r→D)→D) (raw : ScopedInstanceMachine.Data (D := D)) :
    (run w raw).2.2.2=raw.2.2 := by
  dsimp only [run,applyDecision]
  split_ifs <;> rfl

end ImpDichotomy.Complexity.NonlinearDomainStepMachine
