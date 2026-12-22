import ImpDichotomy.Complexity.MachinePairTables
import ImpDichotomy.Complexity.MachineContextFilter
import ImpDichotomy.Complexity.MachineRationalRows

/-! # Actual simultaneous triangle filtering

Each cell and each intermediate variable is traversed through an explicit
row list. The unchanged input network is the mapping context. Existential
quantification over the fixed domain is a genuinely finite table operation.
-/

namespace ImpDichotomy.Complexity.PairPassMachine

open Turing Computability MachineComposition

variable {D : Type} [Fintype D] [DecidableEq D]

abbrev Context := (ℕ × ℕ) × PairTableMachine.Matrix (D := D)
abbrev contextEncoding := PairTableMachine.lookupEncoding (D := D)
abbrev valueEncoding := ProductMachine.encoding (singletonEncoding (D × D)) (contextEncoding (D := D))
abbrev triangleEncoding := ProductMachine.encoding finEncodingNatBool (valueEncoding (D := D))

def triangle (data : ℕ × ((D × D) × Context (D := D))) : Bool :=
  decide (∃c : D,
    (data.2.1.1,c)∈PairTableMachine.lookup ((data.2.2.1.1,data.1),data.2.2.2) ∧
    (c,data.2.1.2)∈PairTableMachine.lookup ((data.1,data.2.2.1.2),data.2.2.2))

noncomputable def triangleComputableInPolyTime :
    TM2ComputableInPolyTime (triangleEncoding (D := D)) finEncodingBoolBool triangle := by
  have hz := productFirstTotalComputableInPolyTime finEncodingNatBool (valueEncoding (D := D))
  have ht := productSecondTotalComputableInPolyTime finEncodingNatBool (valueEncoding (D := D))
  have hab := MachineComposition.comp ht (productFirstTotalComputableInPolyTime (singletonEncoding (D × D)) (contextEncoding (D := D)))
  have hc := MachineComposition.comp ht (productSecondTotalComputableInPolyTime (singletonEncoding (D × D)) (contextEncoding (D := D)))
  have hxy := MachineComposition.comp hc (productFirstTotalComputableInPolyTime PairTableMachine.indicesEncoding (PairTableMachine.encoding (D := D)))
  have hm := MachineComposition.comp hc (productSecondTotalComputableInPolyTime PairTableMachine.indicesEncoding (PairTableMachine.encoding (D := D)))
  have hx := MachineComposition.comp hxy (productFirstTotalComputableInPolyTime finEncodingNatBool finEncodingNatBool)
  have hy := MachineComposition.comp hxy (productSecondTotalComputableInPolyTime finEncodingNatBool finEncodingNatBool)
  have hleft := MachineComposition.comp (fanoutComputableInPolyTime ProductMachine.Symbol.separator
    (fanoutComputableInPolyTime ProductMachine.Symbol.separator hx hz) hm) (PairTableMachine.lookupComputableInPolyTime (D := D))
  have hright := MachineComposition.comp (fanoutComputableInPolyTime ProductMachine.Symbol.separator
    (fanoutComputableInPolyTime ProductMachine.Symbol.separator hz hy) hm) (PairTableMachine.lookupComputableInPolyTime (D := D))
  have htest := FinitePredicateMachine.computableInPolyTime
    (ProductMachine.encoding (singletonEncoding (D × D))
      (ProductMachine.encoding (DomainTableMachine.elementEncoding (D := D × D)) (DomainTableMachine.elementEncoding (D := D × D))))
    (fun p : (D × D) × (Finset (D × D) × Finset (D × D)) => decide (∃c : D,(p.1.1,c)∈p.2.1 ∧ (c,p.1.2)∈p.2.2))
  exact MachineComposition.comp (fanoutComputableInPolyTime ProductMachine.Symbol.separator hab
    (fanoutComputableInPolyTime ProductMachine.Symbol.separator hleft hright)) htest

def triangleEntry (data : PairTableMachine.Row (D := D) × (ℕ × ((D × D) × Context (D := D)))) : Bool :=
  triangle data.2

noncomputable def triangleEntryComputableInPolyTime :
    TM2ComputableInPolyTime (ProductMachine.encoding (PairTableMachine.rowEncoding (D := D))
      (triangleEncoding (D := D))) finEncodingBoolBool triangleEntry :=
  MachineComposition.comp (productSecondTotalComputableInPolyTime (PairTableMachine.rowEncoding (D := D))
    (triangleEncoding (D := D))) triangleComputableInPolyTime

def supported (data : (D × D) × Context (D := D)) : Bool :=
  (IndexedContextMapMachine.mapFrom triangleEntry data 0 data.2.2).all id

noncomputable def supportedComputableInPolyTime :
    TM2ComputableInPolyTime (valueEncoding (D := D)) finEncodingBoolBool supported := by
  have hc := productSecondTotalComputableInPolyTime (singletonEncoding (D × D)) (contextEncoding (D := D))
  have hm := MachineComposition.comp hc (productSecondTotalComputableInPolyTime PairTableMachine.indicesEncoding (PairTableMachine.encoding (D := D)))
  have hinput := fanoutComputableInPolyTime ProductMachine.Symbol.separator hm (idComputableInPolyTime (valueEncoding (D := D)))
  have hmap := MachineComposition.comp hinput (IndexedContextMapMachine.computableInPolyTime (PairTableMachine.rowEncoding (D := D))
    finEncodingBoolBool (valueEncoding (D := D)) triangleEntry triangleEntryComputableInPolyTime)
  exact MachineComposition.comp hmap BooleanListMachine.allComputableInPolyTime

abbrev rowContextEncoding := ProductMachine.encoding finEncodingNatBool (PairTableMachine.encoding (D := D))
abbrev cellEncoding := ProductMachine.encoding (DomainTableMachine.elementEncoding (D := D × D))
  (ProductMachine.encoding finEncodingNatBool (rowContextEncoding (D := D)))

noncomputable def filterCell (data : Finset (D × D) × (ℕ × (ℕ × PairTableMachine.Matrix (D := D)))) : Finset (D × D) :=
  (data.1.toList.filter (fun ab => supported (ab,((data.2.2.1,data.2.1),data.2.2.2)))).toFinset

noncomputable def filterCellComputableInPolyTime :
    TM2ComputableInPolyTime (cellEncoding (D := D)) (DomainTableMachine.elementEncoding (D := D × D)) filterCell := by
  have hs := productFirstTotalComputableInPolyTime (DomainTableMachine.elementEncoding (D := D × D))
    (ProductMachine.encoding finEncodingNatBool (rowContextEncoding (D := D)))
  have ht := productSecondTotalComputableInPolyTime (DomainTableMachine.elementEncoding (D := D × D))
    (ProductMachine.encoding finEncodingNatBool (rowContextEncoding (D := D)))
  have hy := MachineComposition.comp ht (productFirstTotalComputableInPolyTime finEncodingNatBool (rowContextEncoding (D := D)))
  have hrow := MachineComposition.comp ht (productSecondTotalComputableInPolyTime finEncodingNatBool (rowContextEncoding (D := D)))
  have hx := MachineComposition.comp hrow (productFirstTotalComputableInPolyTime finEncodingNatBool (PairTableMachine.encoding (D := D)))
  have hm := MachineComposition.comp hrow (productSecondTotalComputableInPolyTime finEncodingNatBool (PairTableMachine.encoding (D := D)))
  have hc := fanoutComputableInPolyTime ProductMachine.Symbol.separator
    (fanoutComputableInPolyTime ProductMachine.Symbol.separator hx hy) hm
  have hl := MachineComposition.comp hs (finiteInputFunctionComputableInPolyTime
    (FoldMachine.listEncoding (singletonEncoding (D × D))) .separator (fun S : Finset (D × D) => S.toList))
  have hf := MachineComposition.comp (fanoutComputableInPolyTime ProductMachine.Symbol.separator hl hc)
    (ContextFilterMachine.computableInPolyTime (singletonEncoding (D × D)) (contextEncoding (D := D))
      supported supportedComputableInPolyTime)
  exact MachineComposition.comp hf (DomainTableMachine.collectComputableInPolyTime (D := D × D))

noncomputable def row (data : PairTableMachine.Row (D := D) × (ℕ × PairTableMachine.Matrix (D := D))) : PairTableMachine.Row (D := D) :=
  IndexedContextMapMachine.mapFrom filterCell data.2 0 data.1

noncomputable def rowComputableInPolyTime :
    TM2ComputableInPolyTime (ProductMachine.encoding (PairTableMachine.rowEncoding (D := D))
      (rowContextEncoding (D := D))) (PairTableMachine.rowEncoding (D := D)) row :=
  IndexedContextMapMachine.computableInPolyTime (DomainTableMachine.elementEncoding (D := D × D))
    (DomainTableMachine.elementEncoding (D := D × D)) (rowContextEncoding (D := D)) filterCell filterCellComputableInPolyTime

noncomputable def pass (matrix : PairTableMachine.Matrix (D := D)) : PairTableMachine.Matrix (D := D) :=
  IndexedContextMapMachine.mapFrom row matrix 0 matrix

noncomputable def computableInPolyTime :
    TM2ComputableInPolyTime (PairTableMachine.encoding (D := D)) (PairTableMachine.encoding (D := D)) pass :=
  MachineComposition.comp (fanoutComputableInPolyTime FoldMachine.ListSymbol.separator
    (idComputableInPolyTime (PairTableMachine.encoding (D := D))) (idComputableInPolyTime (PairTableMachine.encoding (D := D))))
    (IndexedContextMapMachine.computableInPolyTime (PairTableMachine.rowEncoding (D := D)) (PairTableMachine.rowEncoding (D := D))
      (PairTableMachine.encoding (D := D)) row rowComputableInPolyTime)

theorem mem_filterCell (S : Finset (D × D)) (x y : ℕ) (matrix : PairTableMachine.Matrix (D := D)) (ab : D × D) :
    ab∈filterCell (S,(y,(x,matrix))) ↔ ab∈S ∧ supported (ab,((x,y),matrix))=true := by
  simp only [filterCell,List.mem_toFinset,List.mem_filter,Finset.mem_toList]

theorem row_length (data : PairTableMachine.Row (D := D) × (ℕ × PairTableMachine.Matrix (D := D))) :
    (row data).length=data.1.length := by
  have h := RationalRowMachine.mapFrom_ofFn filterCell data.2 0 data.1.length data.1.get
  rw [List.ofFn_get] at h
  rw [row,h,List.length_ofFn]

theorem pass_length (matrix : PairTableMachine.Matrix (D := D)) : (pass matrix).length=matrix.length := by
  have h := RationalRowMachine.mapFrom_ofFn row matrix 0 matrix.length matrix.get
  rw [List.ofFn_get] at h
  rw [pass,h,List.length_ofFn]

theorem pass_encoding_length (matrix : PairTableMachine.Matrix (D := D)) :
    ((PairTableMachine.encoding (D := D)).encode (pass matrix)).length=((PairTableMachine.encoding (D := D)).encode matrix).length := by
  have h := RationalRowMachine.mapFrom_ofFn row matrix 0 matrix.length matrix.get
  rw [List.ofFn_get] at h
  rw [pass,h,PairTableMachine.encoding_length,PairTableMachine.encoding_length,List.map_ofFn]
  simp only [Function.comp_def,row_length]
  simp only [List.get_eq_getElem]
  exact congrArg List.sum (List.ofFn_getElem_eq_map (l := matrix) (f := fun r => 2*r.length+1))

theorem triangle_canonical {n : ℕ} (R : CSP.PairNetwork (Fin n) D) (x y z : Fin n) (ab : D × D) :
    triangle (z.val,(ab,((x.val,y.val),PairTableMachine.canonical R)))=
      decide (∃c : D,(ab.1,c)∈R (x,z) ∧ (c,ab.2)∈R (z,y)) := by
  simp only [triangle,PairTableMachine.lookup_canonical]

theorem supported_canonical {n : ℕ} (R : CSP.PairNetwork (Fin n) D) (x y : Fin n) (ab : D × D) :
    supported (ab,((x.val,y.val),PairTableMachine.canonical R))=true ↔
      ∀z,∃c : D,(ab.1,c)∈R (x,z) ∧ (c,ab.2)∈R (z,y) := by
  rw [supported,PairTableMachine.canonical,RationalRowMachine.mapFrom_ofFn]
  simp only [List.all_eq_true,List.mem_ofFn,triangleEntry,Nat.zero_add]
  constructor
  · intro h z
    have hz := h _ ⟨z,rfl⟩
    change triangle (z.val,(ab,((x.val,y.val),PairTableMachine.canonical R)))=true at hz
    simpa only [triangle_canonical,decide_eq_true_eq] using hz
  · intro h b hb
    obtain ⟨z,rfl⟩:=hb
    change triangle (z.val,(ab,((x.val,y.val),PairTableMachine.canonical R)))=true
    simpa only [triangle_canonical,decide_eq_true_eq] using h z

theorem pass_canonical {n : ℕ} (R : CSP.PairNetwork (Fin n) D) :
    pass (PairTableMachine.canonical R)=PairTableMachine.canonical (CSP.pairFilter R) := by
  rw [pass,PairTableMachine.canonical,RationalRowMachine.mapFrom_ofFn]
  apply congrArg List.ofFn
  funext x
  rw [row,RationalRowMachine.mapFrom_ofFn]
  apply congrArg List.ofFn
  funext y
  apply Finset.ext
  intro ab
  rcases ab with ⟨a,b⟩
  simp only [Nat.zero_add,mem_filterCell,CSP.mem_pairFilter_iff]
  exact and_congr_right (fun _ => supported_canonical R x y (a,b))

end ImpDichotomy.Complexity.PairPassMachine
