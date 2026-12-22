import ImpDichotomy.Complexity.MachineFinitePredicate
import ImpDichotomy.Complexity.MachineFiniteData
import ImpDichotomy.Complexity.MachineListFlatten
import ImpDichotomy.Complexity.MachineOptionValue
import ImpDichotomy.Complexity.MachineBooleanLists
import ImpDichotomy.Complexity.MachineIndexedConstraints
import ImpDichotomy.Complexity.MachineContextBooleanScans
import ImpDichotomy.Complexity.MachineCertificateListEncoding
import ImpDichotomy.Complexity.MachineListLength
import ImpDichotomy.CSP.ArcConsistency

/-! # Actual finite-domain tables for CSP preprocessing

The domain D is fixed and finite. A subset of D is therefore one letter of
a fixed finite alphabet; the variable-indexed list of such letters is held
on stacks. Dynamic lookup uses binary indices, with the empty subset as the
out-of-range result. Fuel is generated from the actual subset cardinalities.
-/

namespace ImpDichotomy.Complexity.DomainTableMachine

open Turing Computability MachineComposition

variable {D : Type} [Fintype D] [DecidableEq D]

abbrev elementEncoding := singletonEncoding (Finset D)
abbrev encoding := FoldMachine.listEncoding (elementEncoding (D := D))

omit [DecidableEq D] in
theorem encoding_length (domains : List (Finset D)) : ((encoding (D := D)).encode domains).length=2*domains.length := by
  change (FoldMachine.encodeList (singletonEncoding (Finset D)) domains).length=_
  rw [CertificateListMachine.encodeList_singleton,CertificateListMachine.recode_length]

def mass (domains : List (Finset D)) : ℕ := (domains.map Finset.card).sum

def lookup (pair : ℕ × List (Finset D)) : Finset D := pair.2[pair.1]?.getD ∅

noncomputable def lookupComputableInPolyTime :
    TM2ComputableInPolyTime (ProductMachine.encoding finEncodingNatBool (encoding (D := D)))
      (elementEncoding (D := D)) lookup := by
  have hi := MachineComposition.comp (productSwapComputableInPolyTime finEncodingNatBool (encoding (D := D)))
    (ListIndexMachine.computableInPolyTime (elementEncoding (D := D)))
  exact MachineComposition.comp hi (optionGetDComputableInPolyTime (elementEncoding (D := D)) ∅)

def member (pair : D × (ℕ × List (Finset D))) : Bool := decide (pair.1∈lookup pair.2)

noncomputable def memberComputableInPolyTime :
    TM2ComputableInPolyTime (ProductMachine.encoding (singletonEncoding D)
      (ProductMachine.encoding finEncodingNatBool (encoding (D := D)))) finEncodingBoolBool member := by
  have ha := productFirstTotalComputableInPolyTime (singletonEncoding D)
    (ProductMachine.encoding finEncodingNatBool (encoding (D := D)))
  have hp := productSecondTotalComputableInPolyTime (singletonEncoding D)
    (ProductMachine.encoding finEncodingNatBool (encoding (D := D)))
  have hs := MachineComposition.comp hp lookupComputableInPolyTime
  exact MachineComposition.comp (fanoutComputableInPolyTime ProductMachine.Symbol.separator ha hs)
    (FinitePredicateMachine.computableInPolyTime (ProductMachine.encoding (singletonEncoding D) (elementEncoding (D := D)))
      (fun pair : D × Finset D => decide (pair.1∈pair.2)))

def massMarkers (domains : List (Finset D)) : List Unit := domains.flatMap (fun S => List.replicate S.card ())

noncomputable def massMarkersComputableInPolyTime :
    TM2ComputableInPolyTime (encoding (D := D)) (FoldMachine.listEncoding (singletonEncoding Unit)) massMarkers :=
  ListFlattenMachine.flatMapComputableInPolyTime (elementEncoding (D := D)) (singletonEncoding Unit)
    (fun S => List.replicate S.card ())
    (finiteInputFunctionComputableInPolyTime (FoldMachine.listEncoding (singletonEncoding Unit)) .separator
      (fun S : Finset D => List.replicate S.card ()))

noncomputable def massComputableInPolyTime : TM2ComputableInPolyTime (encoding (D := D)) finEncodingNatBool mass := by
  have h := MachineComposition.comp (massMarkersComputableInPolyTime (D := D)) (ListLengthMachine.computableInPolyTime (singletonEncoding Unit))
  have he : (fun domains : List (Finset D) => (massMarkers domains).length)=mass := by
    funext domains
    simp only [mass,massMarkers,List.length_flatMap,List.length_replicate]
  simpa only [Function.comp_def,he] using h

omit [Fintype D] [DecidableEq D] in
theorem massMarkers_length (domains : List (Finset D)) : (massMarkers domains).length=(domains.map Finset.card).sum := by
  simp only [massMarkers,List.length_flatMap,List.length_replicate]

omit [Fintype D] [DecidableEq D] in
theorem massMarkers_ofFn {n : ℕ} (domains : CSP.Domains (Fin n) D) :
    (massMarkers (List.ofFn domains)).length=CSP.domainMass domains := by
  rw [massMarkers_length,List.map_ofFn,List.sum_ofFn]
  rfl

omit [Fintype D] [DecidableEq D] in
theorem mass_ofFn {n : ℕ} (domains : CSP.Domains (Fin n) D) : mass (List.ofFn domains)=CSP.domainMass domains := by
  rw [mass,List.map_ofFn,List.sum_ofFn]
  rfl

def hasEmpty (domains : List (Finset D)) : Bool := domains.any (fun S => decide (S=∅))

noncomputable def hasEmptyComputableInPolyTime : TM2ComputableInPolyTime (encoding (D := D)) finEncodingBoolBool hasEmpty := by
  have ht := FinitePredicateMachine.computableInPolyTime
    (ProductMachine.encoding (elementEncoding (D := D)) (singletonEncoding Unit))
    (fun pair : Finset D × Unit => decide (pair.1=∅))
  have ha := ContextBooleanScanMachine.anyComputableInPolyTime (elementEncoding (D := D)) (singletonEncoding Unit)
    (fun pair : Finset D × Unit => decide (pair.1=∅)) ht
  have hi := fanoutComputableInPolyTime FoldMachine.ListSymbol.separator (idComputableInPolyTime (encoding (D := D)))
    (constantEncodedComputableInPolyTime (encoding (D := D)) (singletonEncoding Unit) ())
  exact MachineComposition.comp hi ha

omit [Fintype D] in
theorem hasEmpty_eq_true (domains : List (Finset D)) : hasEmpty domains=true ↔ ∃S∈domains,S=∅ := by
  simp only [hasEmpty,List.any_eq_true,decide_eq_true_eq]

omit [Fintype D] [DecidableEq D] in
theorem lookup_ofFn {n : ℕ} (domains : CSP.Domains (Fin n) D) (i : Fin n) :
    lookup (i.val,List.ofFn domains)=domains i := by
  simp only [lookup,List.getElem?_ofFn,dif_pos i.isLt,Option.getD_some]

def collectAutomaton : FiniteAutomaton (FoldMachine.ListSymbol D) (Finset D) (Finset D) where
  start := ∅
  step S letter := match letter with | .data a => insert a S | .separator => S
  finish := id

theorem collect_fold (values : List D) (S : Finset D) :
    (FoldMachine.encodeList (singletonEncoding D) values).foldl collectAutomaton.step S=S∪values.toFinset := by
  induction values generalizing S with
  | nil => simp [FoldMachine.encodeList_nil]
  | cons a values ih =>
    simp only [FoldMachine.encodeList_cons,singletonEncoding,List.map_cons,List.map_nil,List.cons_append,List.nil_append,
      List.foldl_cons,collectAutomaton,List.toFinset_cons]
    change (FoldMachine.encodeList (singletonEncoding D) values).foldl collectAutomaton.step (insert a S)=
      S∪insert a values.toFinset
    rw [ih]
    simp only [Finset.insert_union,Finset.union_insert]

noncomputable def collectComputableInPolyTime :
    TM2ComputableInPolyTime (FoldMachine.listEncoding (singletonEncoding D)) (elementEncoding (D := D)) List.toFinset := by
  have h := FiniteAutomatonMachine.computableInPolyTime (collectAutomaton (D := D))
  exact {
    tm := h.tm
    inputAlphabet := h.inputAlphabet
    outputAlphabet := h.outputAlphabet
    time := h.time
    outputsFun values := by
      have hh := h.outputsFun (FoldMachine.encodeList (singletonEncoding D) values)
      have he : collectAutomaton.run (FoldMachine.encodeList (singletonEncoding D) values)=values.toFinset := by
        change (FoldMachine.encodeList (singletonEncoding D) values).foldl collectAutomaton.step ∅=values.toFinset
        simpa only [Finset.empty_union] using collect_fold (D := D) values (∅ : Finset D)
      simpa only [he,FoldMachine.listEncoding,listEncoding] using hh }

end ImpDichotomy.Complexity.DomainTableMachine
