import ImpDichotomy.Complexity.MachineIndicatorCoordinates
import ImpDichotomy.Complexity.MachineNatListEquality
import ImpDichotomy.Complexity.MachineFiniteData
import ImpDichotomy.Algorithm.FiniteGeneratorClosure
import ImpDichotomy.Algorithm.GeneratorIndicatorAccess

/-! # Genuine indicator-feature evaluation for algebraic generator closure

Every support value is obtained by the existing dynamic binary-index
lookup. Missing coordinates remain none and cannot equal an expected domain
letter. The comparison uses injective fixed finite tags and the checked
binary list-equality machine. No assignment word enters finite control.
-/

namespace ImpDichotomy.Complexity.GeneratorIndicatorMachine

open Turing Computability MachineComposition Algorithm Reconstruction LinearAlgebra

variable {D : Type} [Fintype D] {q n d : ℕ}

def optionalTag (enumeration : D ≃ Fin q) : Option D → ℕ
  | none => 0
  | some a => (enumeration a).val+1

omit [Fintype D] in
theorem optionalTag_injective (enumeration : D ≃ Fin q) : Function.Injective (optionalTag enumeration) := by
  intro a b h
  cases a with
  | none => cases b with
    | none => rfl
    | some b => simp only [optionalTag] at h; omega
  | some a => cases b with
    | none => simp only [optionalTag] at h; omega
    | some b =>
      apply congrArg some
      apply enumeration.injective
      apply Fin.ext
      simpa only [optionalTag,Nat.add_right_cancel_iff] using h

abbrev valuesEncoding := LabeledPolynomialMachine.valuesEncoding (D := D)
abbrev coordinateEncoding := SparseQueryMachine.domainCoordinateEncoding (D := D)
abbrev coordinatesEncoding := IndicatorCoordinateMachine.outputEncoding (D := D)
def entryEncoding := ProductMachine.encoding (coordinateEncoding (D := D)) (valuesEncoding (D := D))
def encoding := ProductMachine.encoding (coordinatesEncoding (D := D)) (valuesEncoding (D := D))

def entry (enumeration : D ≃ Fin q) (pair : SparseQueryMachine.DomainCoordinate D × List D) : RationalCoefficient :=
  let actual:=IndexedConstraintMachine.scopeValues (pair.1.1,pair.2)
  let expected:=pair.1.2.map some
  if actual.map (optionalTag enumeration)=expected.map (optionalTag enumeration) then .rawOne else .rawZero

noncomputable def entryComputableInPolyTime (enumeration : D ≃ Fin q) :
    TM2ComputableInPolyTime (entryEncoding (D := D)) RawFractionMachine.encoding (entry enumeration) := by
  letI := indexedDomainDecidableEq enumeration
  have hc := productFirstTotalComputableInPolyTime (coordinateEncoding (D := D)) (valuesEncoding (D := D))
  have hv := productSecondTotalComputableInPolyTime (coordinateEncoding (D := D)) (valuesEncoding (D := D))
  have hs := MachineComposition.comp hc (productFirstTotalComputableInPolyTime FiniteSupportMachine.encoding (valuesEncoding (D := D)))
  have he := MachineComposition.comp hc (productSecondTotalComputableInPolyTime FiniteSupportMachine.encoding (valuesEncoding (D := D)))
  have hlookup := MachineComposition.comp (fanoutComputableInPolyTime ProductMachine.Symbol.separator hs hv)
    (IndexedConstraintMachine.scopesComputableInPolyTime (D := D))
  have htag := finiteInputFunctionComputableInPolyTime finEncodingNatBool false (optionalTag enumeration)
  have hactual := MachineComposition.comp hlookup
    (encodedListMapComputableInPolyTime (singletonEncoding (Option D)) finEncodingNatBool (optionalTag enumeration) htag)
  have hexpected := MachineComposition.comp he
    (encodedListMapComputableInPolyTime (singletonEncoding D) finEncodingNatBool
      (fun a => optionalTag enumeration (some a))
      (finiteInputFunctionComputableInPolyTime finEncodingNatBool false (fun a => optionalTag enumeration (some a))))
  have heq := MachineComposition.comp (fanoutComputableInPolyTime ProductMachine.Symbol.separator hactual hexpected)
    NatListEqualityMachine.computableInPolyTime
  have hscalar := finiteInputFunctionComputableInPolyTime RawFractionMachine.encoding .separator
    (fun b : Bool => if b then RationalCoefficient.rawOne else RationalCoefficient.rawZero)
  have hadapter : TM2ComputableInPolyTime finEncodingBoolBool (singletonEncoding Bool) id :=
    encodedMapComputableInPolyTime _ _ _ id false (fun _ => rfl)
  have h := MachineComposition.comp (MachineComposition.comp heq hadapter) hscalar
  change TM2ComputableInPolyTime (entryEncoding (D := D)) RawFractionMachine.encoding
    (fun pair => if (IndexedConstraintMachine.scopeValues (pair.1.1,pair.2)).map (optionalTag enumeration)=
      (pair.1.2.map some).map (optionalTag enumeration) then RationalCoefficient.rawOne else RationalCoefficient.rawZero)
  simpa only [Function.comp_def,id_eq,entry,List.map_map,decide_eq_true_eq] using h

def row (enumeration : D ≃ Fin q) (pair : List (SparseQueryMachine.DomainCoordinate D) × List D) : List RationalCoefficient :=
  pair.1.map (fun c => entry enumeration (c,pair.2))

noncomputable def rowComputableInPolyTime (enumeration : D ≃ Fin q) :
    TM2ComputableInPolyTime (encoding (D := D)) RationalRowMachine.encoding (row enumeration) :=
  encodedListMapWithContextComputableInPolyTime (coordinateEncoding (D := D)) RawFractionMachine.encoding
    (valuesEncoding (D := D)) (entry enumeration) (entryComputableInPolyTime enumeration)

def feature (enumeration : D ≃ Fin q) (pair : List D × List (SparseQueryMachine.DomainCoordinate D)) : List RationalCoefficient :=
  row enumeration (pair.2,pair.1)

noncomputable def computableInPolyTime (enumeration : D ≃ Fin q) :
    TM2ComputableInPolyTime (ProductMachine.encoding (valuesEncoding (D := D)) (coordinatesEncoding (D := D)))
      RationalRowMachine.encoding (feature enumeration) :=
  MachineComposition.comp (productSwapComputableInPolyTime (valuesEncoding (D := D)) (coordinatesEncoding (D := D)))
    (rowComputableInPolyTime enumeration)

omit [Fintype D] in
theorem row_length (enumeration : D ≃ Fin q) (coords : List (SparseQueryMachine.DomainCoordinate D)) (values : List D) :
    (row enumeration (coords,values)).length=coords.length := List.length_map _

def entryValue (enumeration : D ≃ Fin q) (pair : SparseQueryMachine.DomainCoordinate D × List D) : ℚ :=
  if (IndexedConstraintMachine.scopeValues (pair.1.1,pair.2)).map (optionalTag enumeration)=
      (pair.1.2.map some).map (optionalTag enumeration) then 1 else 0

omit [Fintype D] in
theorem entry_eq_ofRat (enumeration : D ≃ Fin q) (pair : SparseQueryMachine.DomainCoordinate D × List D) :
    entry enumeration pair=RationalCoefficient.ofRat (entryValue enumeration pair) := by
  dsimp only [entry,entryValue]
  split <;> rfl

def rawColumn (enumeration : D ≃ Fin q) (coords : List (SparseQueryMachine.DomainCoordinate D)) (values : List D) : Row coords.length :=
  fun i => entryValue enumeration (coords.get i,values)

omit [Fintype D] in
theorem row_rawColumn (enumeration : D ≃ Fin q) (coords : List (SparseQueryMachine.DomainCoordinate D)) (values : List D) :
    row enumeration (coords,values)=RationalRowMachine.canonicalRow (rawColumn enumeration coords values) := by
  unfold row RationalRowMachine.canonicalRow rawColumn
  have h := List.ofFn_getElem_eq_map coords (fun c => RationalCoefficient.ofRat (entryValue enumeration (c,values)))
  trans coords.map (fun c => RationalCoefficient.ofRat (entryValue enumeration (c,values)))
  · apply List.map_congr_left
    intro c _
    exact entry_eq_ofRat enumeration (c,values)
  · rw [← h]
    simp only [List.get_eq_getElem]

omit [Fintype D] in
theorem scopeValues_canonical (S : SmallSupport (Fin n) d) (a : S.val → D) (φ : Fin n → D) :
    IndexedConstraintMachine.scopeValues ((SparseQueryMachine.domainCoordinateData S a).1,List.ofFn φ)=
      List.ofFn (fun i : Fin S.val.card => some (φ ((finiteScopeIndex S.val).symm i).val)) := by
  simp only [IndexedConstraintMachine.scopeValues,SparseQueryMachine.domainCoordinateData,SparseQueryMachine.supportData,
    List.map_ofFn,Function.comp_def,IndexedConstraintMachine.lookupValue]
  apply congrArg List.ofFn
  funext i
  simp only [List.getElem?_ofFn,dif_pos ((finiteScopeIndex S.val).symm i).val.isLt]

omit [Fintype D] in
theorem entry_canonical (enumeration : D ≃ Fin q) (S : SmallSupport (Fin n) d)
    (a : S.val → D) (φ : Fin n → D) :
    entry enumeration (SparseQueryMachine.domainCoordinateData S a,List.ofFn φ)=
      RationalCoefficient.ofRat (FiniteGeneratorClosure.nativeIndicator enumeration d φ S a) := by
  have hlist : IndexedConstraintMachine.scopeValues ((SparseQueryMachine.domainCoordinateData S a).1,List.ofFn φ)=
      (SparseQueryMachine.domainCoordinateData S a).2.map some ↔ a=(fun x => φ x.val) := by
    rw [scopeValues_canonical]
    change List.ofFn (fun i : Fin S.val.card => some (φ ((finiteScopeIndex S.val).symm i).val))=
      (List.ofFn (fun i : Fin S.val.card => a ((finiteScopeIndex S.val).symm i))).map some ↔ _
    rw [List.map_ofFn]
    constructor
    · intro h
      have he := List.ofFn_inj.mp h
      funext x
      have hx := congrFun he (finiteScopeIndex S.val x)
      simpa only [Function.comp_def,Equiv.symm_apply_apply,Option.some.injEq] using hx.symm
    · intro h
      subst a
      rfl
  have htags : (IndexedConstraintMachine.scopeValues ((SparseQueryMachine.domainCoordinateData S a).1,List.ofFn φ)).map (optionalTag enumeration)=
      ((SparseQueryMachine.domainCoordinateData S a).2.map some).map (optionalTag enumeration) ↔ a=(fun x => φ x.val) := by
    constructor
    · intro h
      exact hlist.mp ((List.map_injective_iff.mpr (optionalTag_injective enumeration)) h)
    · intro h
      exact congrArg (List.map (optionalTag enumeration)) (hlist.mpr h)
  dsimp only [entry]
  by_cases h : a=(fun x => φ x.val)
  · rw [if_pos (htags.mpr h)]
    simp only [FiniteGeneratorClosure.nativeIndicator,if_pos h]
    rfl
  · rw [if_neg (fun htag => h (htags.mp htag))]
    simp only [FiniteGeneratorClosure.nativeIndicator,if_neg h]
    rfl

theorem row_canonical (enumeration : D ≃ Fin q) (φ : Fin n → D) :
    row enumeration (SparseQueryMachine.domainCoordinateArray (n := n) enumeration d,List.ofFn φ)=
      RationalRowMachine.canonicalRow (FiniteGeneratorClosure.column enumeration d φ) := by
  rw [row,SparseQueryMachine.domainCoordinateArray,List.map_map]
  trans (finiteIndicatorCoordinates (n := n) enumeration d).map
    (fun c => RationalCoefficient.ofRat (FiniteGeneratorClosure.nativeIndicator enumeration d φ c.1 c.2))
  · apply List.map_congr_left
    intro c _
    exact entry_canonical enumeration c.1 c.2 φ
  · have h := List.ofFn_getElem_eq_map (finiteIndicatorCoordinates (n := n) enumeration d)
      (fun c => RationalCoefficient.ofRat (FiniteGeneratorClosure.nativeIndicator enumeration d φ c.1 c.2))
    rw [← h]
    unfold RationalRowMachine.canonicalRow
    apply congrArg List.ofFn
    funext i
    rw [FiniteGeneratorClosure.column_apply_get]
    simp only [List.get_eq_getElem]

end ImpDichotomy.Complexity.GeneratorIndicatorMachine
