import ImpDichotomy.Complexity.MachinePrefixForkWitness

/-! # Actual readback of the two original assignments in a fork witness -/

namespace ImpDichotomy.Complexity.PrefixForkReadbackMachine

open Turing Computability MachineComposition Algorithm

variable {D : Type} [Fintype D]

abbrev valuesEncoding := LabeledPolynomialMachine.valuesEncoding (D := D)
abbrev pointsEncoding := FoldMachine.listEncoding (valuesEncoding (D := D))
abbrev encoding := ProductMachine.encoding UnitVectorMachine.columnsEncoding
  (ProductMachine.encoding finEncodingNatBool (valuesEncoding (D := D)))

def lookup (default : D) (input : ℕ×List D) : D := input.2[input.1]?.getD default

noncomputable def lookupComputableInPolyTime (default : D) :
    TM2ComputableInPolyTime (ProductMachine.encoding finEncodingNatBool (valuesEncoding (D := D)))
      (singletonEncoding D) (lookup default) := by
  have h := MachineComposition.comp (productSwapComputableInPolyTime finEncodingNatBool (valuesEncoding (D := D)))
    (ListIndexMachine.computableInPolyTime (singletonEncoding D))
  simpa only [lookup,Function.comp_def,Prod.swap] using MachineComposition.comp h
    (optionGetDComputableInPolyTime (singletonEncoding D) default)

def secondValue (default : D) (input : ℕ×(PrefixForkInputMachine.Context×List D)) : D :=
  lookup default (PrefixForkInputMachine.secondName (input.1,input.2.1),input.2.2)

noncomputable def secondValueComputableInPolyTime (default : D) :
    TM2ComputableInPolyTime (ProductMachine.encoding finEncodingNatBool
      (ProductMachine.encoding PrefixForkInputMachine.contextEncoding (valuesEncoding (D := D))))
      (singletonEncoding D) (secondValue default) := by
  let ec := ProductMachine.encoding PrefixForkInputMachine.contextEncoding (valuesEncoding (D := D))
  have hx := productFirstTotalComputableInPolyTime finEncodingNatBool ec
  have hc := productSecondTotalComputableInPolyTime finEncodingNatBool ec
  have hn := MachineComposition.comp hc (productFirstTotalComputableInPolyTime PrefixForkInputMachine.contextEncoding (valuesEncoding (D := D)))
  have hw := MachineComposition.comp hc (productSecondTotalComputableInPolyTime PrefixForkInputMachine.contextEncoding (valuesEncoding (D := D)))
  have hi := MachineComposition.comp (fanoutComputableInPolyTime ProductMachine.Symbol.separator hx hn)
    PrefixForkInputMachine.secondNameComputableInPolyTime
  exact MachineComposition.comp (fanoutComputableInPolyTime ProductMachine.Symbol.separator hi hw)
    (lookupComputableInPolyTime default)

def readback (default : D) (input : List Unit×(ℕ×List D)) : List (List D) :=
  let indices:=UnitVectorMachine.indices input.1
  [indices.map (fun j=>lookup default (j,input.2.2)),
    indices.map (fun j=>secondValue default (j,((input.1.length,input.2.1),input.2.2)))]

noncomputable def computableInPolyTime (default : D) :
    TM2ComputableInPolyTime (encoding (D := D)) (pointsEncoding (D := D)) (readback default) := by
  let ec := ProductMachine.encoding finEncodingNatBool (valuesEncoding (D := D))
  have hd := productFirstTotalComputableInPolyTime UnitVectorMachine.columnsEncoding ec
  have hc := productSecondTotalComputableInPolyTime UnitVectorMachine.columnsEncoding ec
  have hi := MachineComposition.comp hc (productFirstTotalComputableInPolyTime finEncodingNatBool (valuesEncoding (D := D)))
  have hw := MachineComposition.comp hc (productSecondTotalComputableInPolyTime finEncodingNatBool (valuesEncoding (D := D)))
  have hindices := MachineComposition.comp hd UnitVectorMachine.indicesComputableInPolyTime
  have hn := MachineComposition.comp hd (ListLengthMachine.computableInPolyTime (singletonEncoding Unit))
  have hsize := fanoutComputableInPolyTime ProductMachine.Symbol.separator hn hi
  have hctx := fanoutComputableInPolyTime ProductMachine.Symbol.separator hsize hw
  have hfirst := MachineComposition.comp (fanoutComputableInPolyTime ProductMachine.Symbol.separator hindices hw)
    (encodedListMapWithContextComputableInPolyTime finEncodingNatBool (singletonEncoding D) (valuesEncoding (D := D))
      (lookup default) (lookupComputableInPolyTime default))
  have hsecond := MachineComposition.comp (fanoutComputableInPolyTime ProductMachine.Symbol.separator hindices hctx)
    (encodedListMapWithContextComputableInPolyTime finEncodingNatBool (singletonEncoding D)
      (ProductMachine.encoding PrefixForkInputMachine.contextEncoding (valuesEncoding (D := D)))
      (secondValue default) (secondValueComputableInPolyTime default))
  have hf := MachineComposition.comp hfirst (FoldMachine.singletonComputableInPolyTime (valuesEncoding (D := D)))
  have hs := MachineComposition.comp hsecond (FoldMachine.singletonComputableInPolyTime (valuesEncoding (D := D)))
  simpa only [readback,Function.comp_def,List.singleton_append] using MachineComposition.comp
    (fanoutComputableInPolyTime ProductMachine.Symbol.separator hf hs)
    (FoldMachine.appendComputableInPolyTime (valuesEncoding (D := D)))

theorem lookup_ofFn (default : D) {N : ℕ} (φ : Fin N→D) (x : Fin N) :
    lookup default (x.val,List.ofFn φ)=φ x := by simp [lookup,x.isLt]

theorem readback_canonical (default : D) {n : ℕ} (i : Fin n)
    (φ : Fin (PrefixForkInstances.declarations n).length→D) :
    readback default (List.replicate n (), (i.val,List.ofFn φ))=
      [List.ofFn (φ∘PrefixForkInstances.first n),List.ofFn (φ∘PrefixForkInstances.second i)] := by
  have hfirst : ((List.finRange n).map Fin.val).map (fun j=>lookup default (j,List.ofFn φ))=
      List.ofFn (φ∘PrefixForkInstances.first n) := by
    rw [List.map_map,←List.ofFn_eq_map]
    apply congrArg List.ofFn
    funext x
    exact lookup_ofFn default φ (PrefixForkInstances.first n x)
  have hsecond : ((List.finRange n).map Fin.val).map (fun j=>secondValue default (j,((n,i.val),List.ofFn φ)))=
      List.ofFn (φ∘PrefixForkInstances.second i) := by
    rw [List.map_map,←List.ofFn_eq_map]
    apply congrArg List.ofFn
    funext x
    exact lookup_ofFn default φ (PrefixForkInstances.second i x)
  simp only [readback,UnitVectorMachine.indices_replicate,List.length_replicate,hfirst,hsecond]

end ImpDichotomy.Complexity.PrefixForkReadbackMachine
