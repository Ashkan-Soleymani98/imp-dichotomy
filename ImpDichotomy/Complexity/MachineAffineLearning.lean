import ImpDichotomy.Complexity.MachineAnchoredAffineLearning
import ImpDichotomy.Complexity.MachineFiniteFieldPins

/-! # Actual full affine equation learning with an outside-point scan

Explicit unit declarations generate zero and unit-vector probes. The first
failed query supplies the anchor, and the actual anchored learner writes the
equation. Absence writes the full equation `0 = 0`. The all-data polynomial
time theorem uses a real total queried TM2 program.
-/

namespace ImpDichotomy.Complexity.FindFirstMachine

variable {A B : Type}

theorem select_flagged_map (predicate : A → Bool) (payload : A → B) (fallback : B) (xs : List A) :
    select Prod.fst (false,fallback) (xs.map (fun a => (predicate a,payload a)))=
      match xs.find? predicate with
      | none => (false,(false,fallback))
      | some a => (true,(true,payload a)) := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    by_cases ha : predicate a=true
    · simp only [List.map_cons,select,ha,if_true,List.find?_cons]
    · simpa only [List.map_cons,select,ha,if_neg,List.find?_cons] using ih

end ImpDichotomy.Complexity.FindFirstMachine

namespace ImpDichotomy.Complexity.AffineLearningMachine

open Turing Computability MachineComposition

variable {F C : Type} [Field F] [Fintype F] [DecidableEq F]

abbrev scalarEncoding := singletonEncoding F
abbrev vectorEncoding := FoldMachine.listEncoding (scalarEncoding (F := F))
def inputEncoding (ec : FinEncoding C) := ProductMachine.encoding UnitVectorMachine.columnsEncoding ec
abbrev queryEncoding (ec : FinEncoding C) := AnchoredAffineLearningMachine.inputEncoding (F := F) ec
abbrev selectedEncoding := ProductMachine.encoding finEncodingBoolBool (vectorEncoding (F := F))

def zero (cols : List Unit) : List F := cols.map (fun _ => 0)

noncomputable def zeroComputableInPolyTime :
    TM2ComputableInPolyTime UnitVectorMachine.columnsEncoding (vectorEncoding (F := F)) zero :=
  encodedListMapComputableInPolyTime (singletonEncoding Unit) (scalarEncoding (F := F)) (fun _ => (0 : F))
    (constantEncodedComputableInPolyTime (singletonEncoding Unit) (scalarEncoding (F := F)) 0)

def unitEntry (input : Unit × (ℕ × List Unit)) : List F := FiniteFieldPinMachine.unit (input.2.2,input.2.1)
def units (cols : List Unit) : List (List F) := IndexedContextMapMachine.mapFrom unitEntry cols 0 cols

noncomputable def unitsComputableInPolyTime :
    TM2ComputableInPolyTime UnitVectorMachine.columnsEncoding (FoldMachine.listEncoding (vectorEncoding (F := F))) units := by
  let ein:=ProductMachine.encoding (singletonEncoding Unit) (ProductMachine.encoding finEncodingNatBool UnitVectorMachine.columnsEncoding)
  have hc:=productSecondTotalComputableInPolyTime (singletonEncoding Unit) (ProductMachine.encoding finEncodingNatBool UnitVectorMachine.columnsEncoding)
  have hi:=MachineComposition.comp hc (productFirstTotalComputableInPolyTime finEncodingNatBool UnitVectorMachine.columnsEncoding)
  have hs:=MachineComposition.comp hc (productSecondTotalComputableInPolyTime finEncodingNatBool UnitVectorMachine.columnsEncoding)
  have hunit:=MachineComposition.comp (fanoutComputableInPolyTime ProductMachine.Symbol.separator hs hi) (FiniteFieldPinMachine.unitComputableInPolyTime (F := F))
  exact MachineComposition.comp (fanoutComputableInPolyTime FoldMachine.ListSymbol.separator
    (idComputableInPolyTime UnitVectorMachine.columnsEncoding) (idComputableInPolyTime UnitVectorMachine.columnsEncoding))
    (IndexedContextMapMachine.computableInPolyTime (singletonEncoding Unit) (vectorEncoding (F := F)) UnitVectorMachine.columnsEncoding unitEntry hunit)

def probes (cols : List Unit) : List (List F) := zero cols::units cols

noncomputable def probesComputableInPolyTime :
    TM2ComputableInPolyTime UnitVectorMachine.columnsEncoding (FoldMachine.listEncoding (vectorEncoding (F := F))) probes := by
  have hz:=MachineComposition.comp (zeroComputableInPolyTime (F := F)) (FoldMachine.singletonComputableInPolyTime (vectorEncoding (F := F)))
  simpa only [Function.comp_def,probes,List.singleton_append] using MachineComposition.comp
    (fanoutComputableInPolyTime FoldMachine.ListSymbol.separator hz (unitsComputableInPolyTime (F := F)))
    (FoldMachine.appendComputableInPolyTime (vectorEncoding (F := F)))

def candidate (oracle : List F × C → Bool) (input : List F × C) : Bool × List F := (Bool.not (oracle input),input.1)

noncomputable def candidateComputableInPolyTime (ec : FinEncoding C) (oracle : List F × C → Bool)
    (htime : TM2ComputableInPolyTime (queryEncoding (F := F) ec) finEncodingBoolBool oracle) :
    TM2ComputableInPolyTime (queryEncoding (F := F) ec) (selectedEncoding (F := F)) (candidate oracle) :=
  fanoutComputableInPolyTime ProductMachine.Symbol.separator (MachineComposition.comp htime booleanNotComputableInPolyTime)
    (productFirstTotalComputableInPolyTime (vectorEncoding (F := F)) ec)

def candidates (oracle : List F × C → Bool) (input : List Unit × C) : List (Bool × List F) :=
  (probes input.1).map (fun v => candidate oracle (v,input.2))

noncomputable def candidatesComputableInPolyTime (ec : FinEncoding C) (oracle : List F × C → Bool)
    (htime : TM2ComputableInPolyTime (queryEncoding (F := F) ec) finEncodingBoolBool oracle) :
    TM2ComputableInPolyTime (inputEncoding ec) (FoldMachine.listEncoding (selectedEncoding (F := F))) (candidates oracle) := by
  have hc:=productFirstTotalComputableInPolyTime UnitVectorMachine.columnsEncoding ec
  have hx:=productSecondTotalComputableInPolyTime UnitVectorMachine.columnsEncoding ec
  have hp:=MachineComposition.comp hc (probesComputableInPolyTime (F := F))
  exact MachineComposition.comp (fanoutComputableInPolyTime ProductMachine.Symbol.separator hp hx)
    (encodedListMapWithContextComputableInPolyTime (vectorEncoding (F := F)) (selectedEncoding (F := F)) ec
      (candidate oracle) (candidateComputableInPolyTime ec oracle htime))

def outside (oracle : List F × C → Bool) (input : List Unit × C) : Bool × List F :=
  let result:=FindFirstMachine.select Prod.fst (false,[]) (candidates oracle input)
  (result.1,result.2.2)

noncomputable def outsideComputableInPolyTime (ec : FinEncoding C) (oracle : List F × C → Bool)
    (htime : TM2ComputableInPolyTime (queryEncoding (F := F) ec) finEncodingBoolBool oracle) :
    TM2ComputableInPolyTime (inputEncoding ec) (selectedEncoding (F := F)) (outside oracle) := by
  have hs:=MachineComposition.comp (candidatesComputableInPolyTime ec oracle htime)
    (FindFirstMachine.computableInPolyTime (selectedEncoding (F := F)) (false,[]) Prod.fst
      (productFirstTotalComputableInPolyTime finEncodingBoolBool (vectorEncoding (F := F))))
  have hf:=MachineComposition.comp hs (productFirstTotalComputableInPolyTime finEncodingBoolBool (selectedEncoding (F := F)))
  have hv:=MachineComposition.comp hs (MachineComposition.comp
    (productSecondTotalComputableInPolyTime finEncodingBoolBool (selectedEncoding (F := F)))
    (productSecondTotalComputableInPolyTime finEncodingBoolBool (vectorEncoding (F := F))))
  exact fanoutComputableInPolyTime ProductMachine.Symbol.separator hf hv

def fullEquation (alphabet : List F) (oracle : List F × C → Bool) (input : List Unit × C) : List F × (List F × F) :=
  if (outside oracle input).1 then AnchoredAffineLearningMachine.equation alphabet oracle ((outside oracle input).2,input.2)
  else (zero input.1,(zero input.1,0))

noncomputable def computableInPolyTime (ec : FinEncoding C) (alphabet : List F) (oracle : List F × C → Bool)
    (htime : TM2ComputableInPolyTime (queryEncoding (F := F) ec) finEncodingBoolBool oracle) :
    TM2ComputableInPolyTime (inputEncoding ec) (AnchoredAffineLearningMachine.equationEncoding (F := F)) (fullEquation alphabet oracle) := by
  have hs:=outsideComputableInPolyTime ec oracle htime
  have hf:=MachineComposition.comp hs (productFirstTotalComputableInPolyTime finEncodingBoolBool (vectorEncoding (F := F)))
  have hv:=MachineComposition.comp hs (productSecondTotalComputableInPolyTime finEncodingBoolBool (vectorEncoding (F := F)))
  have hc:=productSecondTotalComputableInPolyTime UnitVectorMachine.columnsEncoding ec
  have hy:=MachineComposition.comp (fanoutComputableInPolyTime ProductMachine.Symbol.separator hv hc)
    (AnchoredAffineLearningMachine.computableInPolyTime ec alphabet oracle htime)
  have hz:=MachineComposition.comp (productFirstTotalComputableInPolyTime UnitVectorMachine.columnsEncoding ec) (zeroComputableInPolyTime (F := F))
  have hzero:=constantEncodedComputableInPolyTime (inputEncoding ec) (scalarEncoding (F := F)) (0 : F)
  have hn:=fanoutComputableInPolyTime ProductMachine.Symbol.separator hz (fanoutComputableInPolyTime ProductMachine.Symbol.separator hz hzero)
  exact ConditionalMachine.branchComputableInPolyTime _ _ ProductMachine.Symbol.separator hf hy hn

variable {n : ℕ}

theorem unit_replicate (i : Fin n) :
    FiniteFieldPinMachine.unit (List.replicate n (),i.val)=List.ofFn (Pi.single i (1 : F)) := by
  rw [FiniteFieldPinMachine.unit,show List.replicate n ()=List.ofFn (fun _ : Fin n => ()) from (List.ofFn_const n ()).symm,
    RationalRowMachine.mapFrom_ofFn]
  apply congrArg List.ofFn
  funext j
  simp only [FiniteFieldPinMachine.unitEntry,Nat.zero_add,Pi.single_apply]
  by_cases hj : j=i
  · subst j
    simp
  · have hval : j.val≠i.val:=fun h => hj (Fin.ext h)
    simp [hj,hval]

theorem probes_replicate : probes (F := F) (List.replicate n ())=
    (CSP.AffineLearning.outsideProbes F n).map List.ofFn := by
  have hu : units (F := F) (List.replicate n ())=List.ofFn (fun i : Fin n => List.ofFn (Pi.single i (1 : F))) := by
    rw [units,show List.replicate n ()=List.ofFn (fun _ : Fin n => ()) from (List.ofFn_const n ()).symm,
      RationalRowMachine.mapFrom_ofFn]
    apply congrArg List.ofFn
    funext i
    simpa only [unitEntry,Nat.zero_add,List.ofFn_const] using unit_replicate (F := F) i
  simp only [probes,hu,zero,List.map_replicate,CSP.AffineLearning.outsideProbes,List.map_cons,List.map_ofFn,show List.ofFn (0 : Fin n → F)=List.replicate n (0 : F) from List.ofFn_const n 0,Function.comp_def]

theorem outside_replicate (oracle : List F × C → Bool) (context : C) (o : (Fin n → F) → Bool)
    (ho : ∀ v,oracle (List.ofFn v,context)=o v) :
    outside oracle (List.replicate n (),context)=
      match (CSP.AffineLearning.outsideProbes F n).find? (fun v => Bool.not (o v)) with
      | none => (false,[])
      | some v => (true,List.ofFn v) := by
  have he : candidates oracle (List.replicate n (),context)=
      (CSP.AffineLearning.outsideProbes F n).map (fun v => (Bool.not (o v),List.ofFn v)) := by
    rw [candidates,probes_replicate,List.map_map]
    apply List.map_congr_left
    intro v hv
    simp only [candidate,Function.comp_def,ho]
  rw [outside,he,FindFirstMachine.select_flagged_map]
  cases hfind : (CSP.AffineLearning.outsideProbes F n).find? (fun v => Bool.not (o v)) <;> rfl

theorem fullEquation_correct (alphabet : List F) (complete : ∀ a,a∈alphabet)
    (oracle : List F × C → Bool) (context : C) (o : (Fin n → F) → Bool)
    (ho : ∀ v,oracle (List.ofFn v,context)=o v) (c : Fin n → F) (b : F)
    (horacle : ∀ v,o v=true ↔ CSP.AffineLearning.linearValue c v=b) (v : Fin n → F) :
    (AnchoredAffineLearningMachine.decodeEquation n (fullEquation alphabet oracle (List.replicate n (),context))).Holds v ↔
      CSP.AffineLearning.linearValue c v=b := by
  rw [fullEquation,outside_replicate oracle context o ho]
  cases hfind : (CSP.AffineLearning.outsideProbes F n).find? (fun v => Bool.not (o v)) with
  | none =>
    have hfull:=CSP.AffineLearning.no_outside_probe_full o c b horacle hfind v
    simp [zero,AnchoredAffineLearningMachine.decodeEquation,CSP.AffineLearning.AnchoredEquation.Holds,hfull]
  | some t =>
    have hot : o t=false:=by
      have hnot:=List.find?_some hfind
      exact Eq.mp (Bool.not_eq_true' _) hnot
    have hout : CSP.AffineLearning.linearValue c t≠b:=by
      intro ht
      have htrue:=(horacle t).mpr ht
      rw [hot] at htrue
      exact Bool.false_ne_true htrue
    exact AnchoredAffineLearningMachine.equation_correct alphabet complete oracle context o ho c b horacle t hout v

end ImpDichotomy.Complexity.AffineLearningMachine
