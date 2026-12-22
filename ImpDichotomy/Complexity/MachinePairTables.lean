import ImpDichotomy.Complexity.MachineDomainTables
import ImpDichotomy.CSP.PairConsistency

/-! # Actual stack-held pair networks

A network is a list of rows of fixed finite subset symbols. Dynamic row and
column lookup use binary indices and return the empty relation out of range.
No variable-sized network is held in machine control. All definitions and
machine certificates are total on ragged arrays as well as square networks.
-/

namespace ImpDichotomy.Complexity.PairTableMachine

open Turing Computability MachineComposition

variable {D : Type} [Fintype D] [DecidableEq D]

abbrev Row := List (Finset (D × D))
abbrev Matrix := List (Row (D := D))
abbrev rowEncoding := DomainTableMachine.encoding (D := D × D)
abbrev encoding := FoldMachine.listEncoding (rowEncoding (D := D))
abbrev indicesEncoding := ProductMachine.encoding finEncodingNatBool finEncodingNatBool
abbrev lookupEncoding := ProductMachine.encoding indicesEncoding (encoding (D := D))

def lookup (data : (ℕ × ℕ) × Matrix (D := D)) : Finset (D × D) :=
  ((data.2[data.1.1]?).getD [])[data.1.2]?.getD ∅

noncomputable def lookupComputableInPolyTime :
    TM2ComputableInPolyTime (lookupEncoding (D := D)) (DomainTableMachine.elementEncoding (D := D × D)) lookup := by
  have hij := productFirstTotalComputableInPolyTime indicesEncoding (encoding (D := D))
  have hi := MachineComposition.comp hij (productFirstTotalComputableInPolyTime finEncodingNatBool finEncodingNatBool)
  have hj := MachineComposition.comp hij (productSecondTotalComputableInPolyTime finEncodingNatBool finEncodingNatBool)
  have hm := productSecondTotalComputableInPolyTime indicesEncoding (encoding (D := D))
  have hr := MachineComposition.comp (fanoutComputableInPolyTime ProductMachine.Symbol.separator hm hi)
    (ListIndexMachine.computableInPolyTime (rowEncoding (D := D)))
  have hrow := MachineComposition.comp hr (optionGetDComputableInPolyTime (rowEncoding (D := D)) [])
  exact MachineComposition.comp (fanoutComputableInPolyTime ProductMachine.Symbol.separator hj hrow)
    (DomainTableMachine.lookupComputableInPolyTime (D := D × D))

def canonical {n : ℕ} (R : CSP.PairNetwork (Fin n) D) : Matrix (D := D) :=
  List.ofFn (fun x => List.ofFn (fun y => R (x,y)))

omit [Fintype D] [DecidableEq D] in
theorem lookup_canonical {n : ℕ} (R : CSP.PairNetwork (Fin n) D) (x y : Fin n) :
    lookup ((x.val,y.val),canonical R)=R (x,y) := by
  simp only [lookup,canonical,List.getElem?_ofFn,dif_pos x.isLt,Option.getD_some,dif_pos y.isLt]

def massMarkers (matrix : Matrix (D := D)) : List Unit := matrix.flatMap DomainTableMachine.massMarkers
def mass (matrix : Matrix (D := D)) : ℕ := (massMarkers matrix).length

noncomputable def massMarkersComputableInPolyTime :
    TM2ComputableInPolyTime (encoding (D := D)) (FoldMachine.listEncoding (singletonEncoding Unit)) massMarkers :=
  ListFlattenMachine.flatMapComputableInPolyTime (rowEncoding (D := D)) (singletonEncoding Unit)
    DomainTableMachine.massMarkers (DomainTableMachine.massMarkersComputableInPolyTime (D := D × D))

noncomputable def massComputableInPolyTime :
    TM2ComputableInPolyTime (encoding (D := D)) finEncodingNatBool mass :=
  MachineComposition.comp massMarkersComputableInPolyTime (ListLengthMachine.computableInPolyTime (singletonEncoding Unit))

omit [Fintype D] [DecidableEq D] in
theorem mass_canonical {n : ℕ} (R : CSP.PairNetwork (Fin n) D) : mass (canonical R)=CSP.pairMass R := by
  simp only [mass,massMarkers,canonical,List.length_flatMap,List.map_ofFn,Function.comp_def,
    DomainTableMachine.massMarkers_length,List.sum_ofFn,CSP.pairMass,Fintype.sum_prod_type]

omit [DecidableEq D] in
theorem encoding_length (matrix : Matrix (D := D)) :
    ((encoding (D := D)).encode matrix).length=(matrix.map (fun row => 2*row.length+1)).sum := by
  change (FoldMachine.encodeList (rowEncoding (D := D)) matrix).length=_
  rw [FoldMachine.encodeList_length]
  simp only [DomainTableMachine.encoding_length]

end ImpDichotomy.Complexity.PairTableMachine
