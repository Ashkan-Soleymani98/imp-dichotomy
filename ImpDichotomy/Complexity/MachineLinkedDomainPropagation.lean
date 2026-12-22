import ImpDichotomy.Complexity.MachinePartitionEdges
import ImpDichotomy.Complexity.ScopedDomainUpdateCorrectness

/-! # Actual finite value-component propagation over source table edges

Each vertex stores a finite subset of the fixed carrier D. An edge adds
the image of its source subset to its target subset. Binary vertex names
and the entire graph remain on stacks. Out-of-range targets never count
as updates. The compiler runs n*|D|+1 scans and retains constant state size.
Correct identification with native linked components is proved separately.
-/

namespace ImpDichotomy.Complexity.LinkedDomainPropagationMachine

open Turing Computability MachineComposition

variable {D : Type} [Fintype D] [DecidableEq D]

abbrev Edge := PartitionUpdateMachine.Edge (D := D)
abbrev Input := List (Edge (D := D))×List (Finset D)
abbrev Selected := Bool×(ℕ×Finset D)
def encoding := ProductMachine.encoding (PartitionPropagationMachine.edgesEncoding (D := D))
  (DomainTableMachine.encoding (D := D))
def selectedEncoding := ProductMachine.encoding finEncodingBoolBool
  (ProductMachine.encoding finEncodingNatBool (DomainTableMachine.elementEncoding (D := D)))
def calculationEncoding := ProductMachine.encoding (DomainTableMachine.elementEncoding (D := D))
  (ProductMachine.encoding (ListIndexMachine.optionEncoding (DomainTableMachine.elementEncoding (D := D)))
    (DomainTableMachine.elementEncoding (D := D×D)))
def calculationResultEncoding := ProductMachine.encoding finEncodingBoolBool (DomainTableMachine.elementEncoding (D := D))

def image (source : Finset D) (relation : Finset (D×D)) : Finset D :=
  (relation.filter (fun ab => ab.1∈source)).image Prod.snd

def calculation (data : Finset D×(Option (Finset D)×Finset (D×D))) : Bool×Finset D :=
  match data.2.1 with
  | none => (false,∅)
  | some target =>
    let next := target∪image data.1 data.2.2
    (decide (next≠target),next)

noncomputable def calculationComputableInPolyTime :
    TM2ComputableInPolyTime (calculationEncoding (D := D)) (calculationResultEncoding (D := D)) calculation :=
  FiniteEncodedFunctionMachine.computableInPolyTime (calculationEncoding (D := D))
    (calculationResultEncoding (D := D)) ProductMachine.Symbol.separator (false,∅) calculation

def candidate (data : Edge (D := D)×List (Finset D)) : Selected (D := D) :=
  let c := calculation (DomainTableMachine.lookup (data.1.1.1,data.2),(data.2[data.1.1.2]?,data.1.2))
  (c.1,(data.1.1.2,c.2))

noncomputable def candidateComputableInPolyTime :
    TM2ComputableInPolyTime
      (ProductMachine.encoding (PartitionUpdateMachine.edgeEncoding (D := D)) (DomainTableMachine.encoding (D := D)))
      (selectedEncoding (D := D)) candidate := by
  let es := DomainTableMachine.encoding (D := D)
  have he := productFirstTotalComputableInPolyTime (PartitionUpdateMachine.edgeEncoding (D := D)) es
  have hs := productSecondTotalComputableInPolyTime (PartitionUpdateMachine.edgeEncoding (D := D)) es
  have hxy := MachineComposition.comp he (productFirstTotalComputableInPolyTime PairTableMachine.indicesEncoding
    (DomainTableMachine.elementEncoding (D := D×D)))
  have hr := MachineComposition.comp he (productSecondTotalComputableInPolyTime PairTableMachine.indicesEncoding
    (DomainTableMachine.elementEncoding (D := D×D)))
  have hx := MachineComposition.comp hxy (productFirstTotalComputableInPolyTime finEncodingNatBool finEncodingNatBool)
  have hy := MachineComposition.comp hxy (productSecondTotalComputableInPolyTime finEncodingNatBool finEncodingNatBool)
  have hsource := MachineComposition.comp (fanoutComputableInPolyTime ProductMachine.Symbol.separator hx hs)
    (DomainTableMachine.lookupComputableInPolyTime (D := D))
  have htarget := MachineComposition.comp (fanoutComputableInPolyTime ProductMachine.Symbol.separator hs hy)
    (ListIndexMachine.computableInPolyTime (DomainTableMachine.elementEncoding (D := D)))
  have hc := MachineComposition.comp (fanoutComputableInPolyTime ProductMachine.Symbol.separator hsource
    (fanoutComputableInPolyTime ProductMachine.Symbol.separator htarget hr))
    (calculationComputableInPolyTime (D := D))
  have hf := MachineComposition.comp hc (productFirstTotalComputableInPolyTime finEncodingBoolBool
    (DomainTableMachine.elementEncoding (D := D)))
  have hv := MachineComposition.comp hc (productSecondTotalComputableInPolyTime finEncodingBoolBool
    (DomainTableMachine.elementEncoding (D := D)))
  exact fanoutComputableInPolyTime ProductMachine.Symbol.separator hf
    (fanoutComputableInPolyTime ProductMachine.Symbol.separator hy hv)

def first (data : Input (D := D)) : Selected (D := D) :=
  (FindFirstMachine.select Prod.fst (false,(0,∅))
    (data.1.map (fun edge => candidate (edge,data.2)))).2

noncomputable def firstComputableInPolyTime :
    TM2ComputableInPolyTime (encoding (D := D)) (selectedEncoding (D := D)) first := by
  have hm := encodedListMapWithContextComputableInPolyTime (PartitionUpdateMachine.edgeEncoding (D := D))
    (selectedEncoding (D := D)) (DomainTableMachine.encoding (D := D)) candidate candidateComputableInPolyTime
  have hf := productFirstTotalComputableInPolyTime finEncodingBoolBool
    (ProductMachine.encoding finEncodingNatBool (DomainTableMachine.elementEncoding (D := D)))
  have hs := MachineComposition.comp hm
    (FindFirstMachine.computableInPolyTime (selectedEncoding (D := D)) (false,(0,∅)) Prod.fst hf)
  exact MachineComposition.comp hs (productSecondTotalComputableInPolyTime finEncodingBoolBool (selectedEncoding (D := D)))

def applySelected (data : List (Finset D)×Selected (D := D)) : List (Finset D) :=
  if data.2.1 then ScopedDomainUpdateMachine.domains (data.1,data.2.2) else data.1

noncomputable def applySelectedComputableInPolyTime :
    TM2ComputableInPolyTime (ProductMachine.encoding (DomainTableMachine.encoding (D := D)) (selectedEncoding (D := D)))
      (DomainTableMachine.encoding (D := D)) applySelected := by
  let es := DomainTableMachine.encoding (D := D)
  let eu := ScopedDomainUpdateMachine.updateEncoding (D := D)
  have hs := productFirstTotalComputableInPolyTime es (selectedEncoding (D := D))
  have hc := productSecondTotalComputableInPolyTime es (selectedEncoding (D := D))
  have hf := MachineComposition.comp hc (productFirstTotalComputableInPolyTime finEncodingBoolBool eu)
  have hu := MachineComposition.comp hc (productSecondTotalComputableInPolyTime finEncodingBoolBool eu)
  have hy := MachineComposition.comp (fanoutComputableInPolyTime ProductMachine.Symbol.separator hs hu)
    (ScopedDomainUpdateMachine.domainsComputableInPolyTime (D := D))
  exact ConditionalMachine.branchComputableInPolyTime _ es ProductMachine.Symbol.separator hf hy hs

theorem applySelected_length (data : List (Finset D)×Selected (D := D)) :
    (applySelected data).length=data.1.length := by
  dsimp only [applySelected]
  split
  · have h := RationalRowMachine.mapFrom_ofFn ScopedDomainUpdateMachine.entry data.2.2 0 data.1.length data.1.get
    rw [List.ofFn_get] at h
    change (IndexedContextMapMachine.mapFrom ScopedDomainUpdateMachine.entry data.2.2 0 data.1).length=_
    rw [h,List.length_ofFn]
  · rfl

def step (data : Unit×Input (D := D)) : Input (D := D) :=
  (data.2.1,applySelected (data.2.2,first data.2))

noncomputable def stepComputableInPolyTime :
    TM2ComputableInPolyTime (ProductMachine.encoding (singletonEncoding Unit) (encoding (D := D)))
      (encoding (D := D)) step := by
  have hi := productSecondTotalComputableInPolyTime (singletonEncoding Unit) (encoding (D := D))
  have he := MachineComposition.comp hi (productFirstTotalComputableInPolyTime
    (PartitionPropagationMachine.edgesEncoding (D := D)) (DomainTableMachine.encoding (D := D)))
  have hs := MachineComposition.comp hi (productSecondTotalComputableInPolyTime
    (PartitionPropagationMachine.edgesEncoding (D := D)) (DomainTableMachine.encoding (D := D)))
  have hf := MachineComposition.comp hi (firstComputableInPolyTime (D := D))
  have hu := MachineComposition.comp (fanoutComputableInPolyTime ProductMachine.Symbol.separator hs hf)
    (applySelectedComputableInPolyTime (D := D))
  exact fanoutComputableInPolyTime ProductMachine.Symbol.separator he hu

theorem step_length (a : Unit) (data : Input (D := D)) :
    ((encoding (D := D)).encode (step (a,data))).length=((encoding (D := D)).encode data).length := by
  simp only [step,encoding,ProductMachine.encoding_length,DomainTableMachine.encoding_length,applySelected_length]

theorem fold_length (xs : List Unit) (data : Input (D := D)) :
    ((encoding (D := D)).encode (FoldMachine.fold step xs data)).length=((encoding (D := D)).encode data).length := by
  induction xs generalizing data with
  | nil => rfl
  | cons a xs ih => rw [FoldMachine.fold_cons,ih,step_length]

theorem prefixSizeBound :
    FoldMachine.PrefixSizeBound (singletonEncoding Unit) (encoding (D := D)) step Polynomial.X := by
  intro xs data before after _
  rw [fold_length,Polynomial.eval_X,FoldMachine.inputEncoding,ProductMachine.encoding_length]
  dsimp only
  omega

noncomputable def roundsComputableInPolyTime :
    TM2ComputableInPolyTime (FoldMachine.inputEncoding (singletonEncoding Unit) (encoding (D := D)))
      (encoding (D := D)) (fun data => FoldMachine.fold step data.1 data.2) :=
  foldComputableInPolyTime _ _ step stepComputableInPolyTime Polynomial.X prefixSizeBound

def fuel (domains : List (Finset D)) : List Unit :=
  [()]++domains.flatMap (fun _ => List.replicate (Fintype.card D) ())

noncomputable def fuelComputableInPolyTime :
    TM2ComputableInPolyTime (DomainTableMachine.encoding (D := D))
      (FoldMachine.listEncoding (singletonEncoding Unit)) fuel := by
  let eu := FoldMachine.listEncoding (singletonEncoding Unit)
  have htail := ListFlattenMachine.flatMapComputableInPolyTime (DomainTableMachine.elementEncoding (D := D))
    (singletonEncoding Unit) (fun _ => List.replicate (Fintype.card D) ())
    (finiteInputFunctionComputableInPolyTime eu .separator (fun _ : Finset D => List.replicate (Fintype.card D) ()))
  have hhead := constantEncodedComputableInPolyTime (DomainTableMachine.encoding (D := D)) eu [()]
  simpa only [fuel,Function.comp_def] using MachineComposition.comp
    (fanoutComputableInPolyTime FoldMachine.ListSymbol.separator hhead htail)
    (FoldMachine.appendComputableInPolyTime (singletonEncoding Unit))

def stabilize (data : Input (D := D)) : List (Finset D) :=
  (FoldMachine.fold step (fuel data.2) data).2

noncomputable def computableInPolyTime :
    TM2ComputableInPolyTime (encoding (D := D)) (DomainTableMachine.encoding (D := D)) stabilize := by
  have hs := productSecondTotalComputableInPolyTime (PartitionPropagationMachine.edgesEncoding (D := D))
    (DomainTableMachine.encoding (D := D))
  have hf := MachineComposition.comp hs (fuelComputableInPolyTime (D := D))
  have hsetup := fanoutComputableInPolyTime ProductMachine.Symbol.separator hf (idComputableInPolyTime (encoding (D := D)))
  have hr := MachineComposition.comp hsetup (roundsComputableInPolyTime (D := D))
  exact MachineComposition.comp hr hs

end ImpDichotomy.Complexity.LinkedDomainPropagationMachine
