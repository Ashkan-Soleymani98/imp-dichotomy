import ImpDichotomy.Complexity.MachineFiniteAlphabetLookup
import ImpDichotomy.Complexity.MachineIndexedConstraints
import ImpDichotomy.Complexity.MachineFixedTuples
import ImpDichotomy.Complexity.MachineFiniteData
import ImpDichotomy.Algorithm.FiniteScopeIndices
import ImpDichotomy.Complexity.MachineUnitVectors

/-! # Actual fixed-arity operation on stack-held assignment arrays

Only a fixed finite dictionary of k-tuples occurs in control. Arbitrary
assignment arrays are traversed and indexed on stacks. A malformed or
missing input coordinate produces none and is omitted from the result, so
every raw output array has length at most the explicit declaration list.
-/

namespace ImpDichotomy.Complexity.GeneratorOperationMachine

open Turing Computability MachineComposition Algorithm Reconstruction

variable {D : Type} [Fintype D] {q k n : ℕ}

abbrev pointEncoding := LabeledPolynomialMachine.valuesEncoding (D := D)
abbrev tupleEncoding := FoldMachine.listEncoding (pointEncoding (D := D))
abbrev optionEncoding := FoldMachine.listEncoding (singletonEncoding (Option D))

def domainList (enumeration : D ≃ Fin q) : List D := (List.finRange q).map enumeration.symm

omit [Fintype D] in
theorem domainList_complete (enumeration : D ≃ Fin q) (a : D) : a∈domainList enumeration := by
  exact List.mem_map.mpr ⟨enumeration a,by simp,enumeration.symm_apply_apply a⟩

def table (enumeration : D ≃ Fin q) (t : (Fin k → D) → D) :
    FiniteAlphabetLookupMachine.Table (optionEncoding (D := D)).Γ D :=
  (localTuples (domainList enumeration) k).map
    (fun a => ((optionEncoding (D := D)).encode (List.ofFn (fun i => some (a i))),t a))

def alphabetDecidableEq (enumeration : D ≃ Fin q) : DecidableEq (optionEncoding (D := D)).Γ := by
  letI : DecidableEq D := indexedDomainDecidableEq enumeration
  change DecidableEq (FoldMachine.ListSymbol (Option D))
  infer_instance

def applyOptions (enumeration : D ≃ Fin q) (t : (Fin k → D) → D) (values : List (Option D)) : Option D := by
  letI := alphabetDecidableEq enumeration
  exact FiniteAlphabetLookupMachine.lookup (table enumeration t) ((optionEncoding (D := D)).encode values)

noncomputable def applyOptionsComputableInPolyTime (enumeration : D ≃ Fin q) (t : (Fin k → D) → D) :
    TM2ComputableInPolyTime (optionEncoding (D := D)) (singletonEncoding (Option D)) (applyOptions enumeration t) := by
  letI := alphabetDecidableEq enumeration
  have h := MachineComposition.comp (encodingWordComputableInPolyTime (optionEncoding (D := D)))
    (FiniteAlphabetLookupMachine.computableInPolyTime (table enumeration t))
  unfold applyOptions
  simpa only [Function.comp_def] using h

theorem applyOptions_canonical (enumeration : D ≃ Fin q) (t : (Fin k → D) → D) (a : Fin k → D) :
    applyOptions enumeration t (List.ofFn (fun i => some (a i)))=some (t a) := by
  letI := alphabetDecidableEq enumeration
  unfold applyOptions
  apply FiniteAlphabetLookupMachine.lookup_of_unique
  · exact List.mem_map.mpr ⟨a,localTuples_complete (domainList enumeration) (domainList_complete enumeration) _ _,rfl⟩
  · intro b hb
    obtain ⟨a',_,he⟩:=List.mem_map.mp hb
    have hword := congrArg Prod.fst he
    have hlist := congrArg (optionEncoding (D := D)).decode hword
    rw [(optionEncoding (D := D)).decode_encode,(optionEncoding (D := D)).decode_encode] at hlist
    have ha : a'=a := by
      have hf := List.ofFn_inj.mp (Option.some.inj hlist)
      funext i
      exact Option.some.inj (congrFun hf i)
    subst a'
    exact (congrArg Prod.snd he).symm

def valuesAt (pair : List (List D) × ℕ) : List (Option D) := pair.1.map (fun values => values[pair.2]?)

noncomputable def valuesAtComputableInPolyTime :
    TM2ComputableInPolyTime (ProductMachine.encoding (tupleEncoding (D := D)) finEncodingNatBool)
      (optionEncoding (D := D)) valuesAt := by
  have hswap := productSwapComputableInPolyTime (pointEncoding (D := D)) finEncodingNatBool
  have hlookup := MachineComposition.comp hswap (IndexedConstraintMachine.lookupComputableInPolyTime (D := D))
  exact encodedListMapWithContextComputableInPolyTime (pointEncoding (D := D)) (singletonEncoding (Option D))
    finEncodingNatBool (fun pair : List D × ℕ => pair.1[pair.2]?) hlookup

omit [Fintype D] in
theorem valuesAt_canonical (a : Fin k → Fin n → D) (i : Fin n) :
    valuesAt (List.ofFn (fun j => List.ofFn (a j)),i.val)=List.ofFn (fun j => some (a j i)) := by
  simp only [valuesAt,List.map_ofFn,Function.comp_def]
  apply congrArg List.ofFn
  funext j
  simp only [List.getElem?_ofFn,dif_pos i.isLt]

def coordinateEncoding := ProductMachine.encoding (singletonEncoding Unit)
  (ProductMachine.encoding finEncodingNatBool (tupleEncoding (D := D)))

def coordinate (enumeration : D ≃ Fin q) (t : (Fin k → D) → D)
    (pair : Unit × (ℕ × List (List D))) : Option D :=
  applyOptions enumeration t (valuesAt (pair.2.2,pair.2.1))

noncomputable def coordinateComputableInPolyTime (enumeration : D ≃ Fin q) (t : (Fin k → D) → D) :
    TM2ComputableInPolyTime (coordinateEncoding (D := D)) (singletonEncoding (Option D)) (coordinate enumeration t) := by
  have hc := productSecondTotalComputableInPolyTime (singletonEncoding Unit)
    (ProductMachine.encoding finEncodingNatBool (tupleEncoding (D := D)))
  have hp := MachineComposition.comp hc (productSwapComputableInPolyTime finEncodingNatBool (tupleEncoding (D := D)))
  have hv := MachineComposition.comp hp valuesAtComputableInPolyTime
  exact MachineComposition.comp hv (applyOptionsComputableInPolyTime enumeration t)

def encoding := ProductMachine.encoding (tupleEncoding (D := D)) UnitVectorMachine.columnsEncoding

def apply (enumeration : D ≃ Fin q) (t : (Fin k → D) → D) (pair : List (List D) × List Unit) : List D :=
  (IndexedContextMapMachine.mapFrom (coordinate enumeration t) pair.1 0 pair.2).filterMap id

omit [Fintype D] in
theorem flatten_optionToList (values : List (Option D)) :
    (values.map Option.toList).flatten=values.filterMap id := by
  induction values with
  | nil => rfl
  | cons a values ih => cases a <;> simp [ih]

noncomputable def applyComputableInPolyTime (enumeration : D ≃ Fin q) (t : (Fin k → D) → D) :
    TM2ComputableInPolyTime (encoding (D := D)) (pointEncoding (D := D)) (apply enumeration t) := by
  have hs := productSwapComputableInPolyTime (tupleEncoding (D := D)) UnitVectorMachine.columnsEncoding
  have hm := IndexedContextMapMachine.computableInPolyTime (singletonEncoding Unit) (singletonEncoding (Option D))
    (tupleEncoding (D := D)) (coordinate enumeration t) (coordinateComputableInPolyTime enumeration t)
  have hf := ListFlattenMachine.flatMapComputableInPolyTime (singletonEncoding (Option D)) (singletonEncoding D)
    Option.toList (finiteInputFunctionComputableInPolyTime (pointEncoding (D := D)) .separator Option.toList)
  have h := MachineComposition.comp (MachineComposition.comp hs hm) hf
  simpa only [Function.comp_def,apply,List.flatMap_def,flatten_optionToList] using h

theorem apply_length_le (enumeration : D ≃ Fin q) (t : (Fin k → D) → D) (pair : List (List D) × List Unit) :
    (apply enumeration t pair).length≤pair.2.length := by
  have h := List.length_filterMap_le id (IndexedContextMapMachine.mapFrom (coordinate enumeration t) pair.1 0 pair.2)
  have hlen (xs : List Unit) (start : ℕ) :
      (IndexedContextMapMachine.mapFrom (coordinate enumeration t) pair.1 start xs).length=xs.length := by
    induction xs generalizing start with
    | nil => rfl
    | cons a xs ih => simp only [IndexedContextMapMachine.mapFrom,List.length_cons,ih]
  simpa only [apply,hlen] using h

theorem apply_canonical (enumeration : D ≃ Fin q) (t : (Fin k → D) → D) (a : Fin k → Fin n → D) :
    apply enumeration t (List.ofFn (fun j => List.ofFn (a j)),List.replicate n ())=
      List.ofFn (fun i => t (fun j => a j i)) := by
  have hm := RationalRowMachine.mapFrom_ofFn (coordinate enumeration t)
    (List.ofFn (fun j => List.ofFn (a j))) 0 n (fun _ => ())
  rw [List.ofFn_const] at hm
  unfold apply
  rw [hm]
  have hentry (i : Fin n) : coordinate enumeration t ((),(0+i.val,List.ofFn (fun j => List.ofFn (a j))))=
      some (t (fun j => a j i)) := by
    simp only [coordinate,Nat.zero_add,valuesAt_canonical,applyOptions_canonical]
  simp only [hentry]
  have hsome : List.ofFn (fun i => some (t (fun j => a j i)))=
      (List.ofFn (fun i => t (fun j => a j i))).map some := by rw [List.map_ofFn]; rfl
  rw [hsome]
  simp only [List.filterMap_map,Function.comp_def,id_eq,List.filterMap_some]

end ImpDichotomy.Complexity.GeneratorOperationMachine
