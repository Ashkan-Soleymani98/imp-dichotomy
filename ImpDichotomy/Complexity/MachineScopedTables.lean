import ImpDichotomy.Complexity.MachinePairSupport
import ImpDichotomy.Complexity.MachinePartitionUpdates
import ImpDichotomy.Complexity.MachineListProduct
import ImpDichotomy.Complexity.MachineContextFilter

/-! # Actual support and binary projections of supplied scoped tables

Scopes and arbitrary-arity tuples are explicit delimited lists. Only the
fixed domain and its subsets are alphabet symbols. Every table scan therefore
accounts for the actual input words, even when scopes or tables are large.
Tuple admissibility also checks lengths and repeated variable occurrences.
-/

namespace ImpDichotomy.Complexity.ScopedTableMachine

open Turing Computability MachineComposition

variable {D : Type} [Fintype D] [DecidableEq D]

abbrev ConstraintData := List ℕ × List (List D)
abbrev tupleEncoding := LabeledPolynomialMachine.valuesEncoding (D := D)
abbrev tableEncoding := FoldMachine.listEncoding (tupleEncoding (D := D))
def constraintEncoding := ProductMachine.encoding FiniteSupportMachine.encoding (tableEncoding (D := D))
def encoding := ProductMachine.encoding (constraintEncoding (D := D)) (ArcSupportMachine.contextEncoding (D := D))

def existsTuple (data : ConstraintData (D := D) × ArcSupportMachine.Context (D := D)) : Bool :=
  data.1.2.any (fun values => ConsistencyTupleMachine.check (values,(data.1.1,data.2)))

noncomputable def existsTupleComputableInPolyTime :
    TM2ComputableInPolyTime (encoding (D := D)) finEncodingBoolBool existsTuple := by
  have hc := productFirstTotalComputableInPolyTime (constraintEncoding (D := D)) (ArcSupportMachine.contextEncoding (D := D))
  have hctx := productSecondTotalComputableInPolyTime (constraintEncoding (D := D)) (ArcSupportMachine.contextEncoding (D := D))
  have hs := MachineComposition.comp hc (productFirstTotalComputableInPolyTime FiniteSupportMachine.encoding (tableEncoding (D := D)))
  have ht := MachineComposition.comp hc (productSecondTotalComputableInPolyTime FiniteSupportMachine.encoding (tableEncoding (D := D)))
  exact MachineComposition.comp (fanoutComputableInPolyTime ProductMachine.Symbol.separator ht
    (fanoutComputableInPolyTime ProductMachine.Symbol.separator hs hctx))
    (ContextBooleanScanMachine.anyComputableInPolyTime (tupleEncoding (D := D)) (ConsistencyTupleMachine.contextEncoding (D := D))
      ConsistencyTupleMachine.check (ConsistencyTupleMachine.computableInPolyTime (D := D)))

abbrev ProjectionContext := ConstraintData (D := D) × ((ℕ × ℕ) × List (Finset D))
def projectionContextEncoding := ProductMachine.encoding (constraintEncoding (D := D))
  (ProductMachine.encoding PairTableMachine.indicesEncoding (DomainTableMachine.encoding (D := D)))
def valueEncoding := ProductMachine.encoding (singletonEncoding (D × D)) (projectionContextEncoding (D := D))

def query (data : (D × D) × ProjectionContext (D := D)) : PairSupportMachine.Query (D := D) :=
  ((data.2.2.1.1,data.1.1),(data.2.2.1.2,data.1.2))

noncomputable def queryComputableInPolyTime :
    TM2ComputableInPolyTime (valueEncoding (D := D)) (PairSupportMachine.queryEncoding (D := D)) query := by
  have hab := productFirstTotalComputableInPolyTime (singletonEncoding (D × D)) (projectionContextEncoding (D := D))
  have hsplit := MachineComposition.comp hab (finiteInputFunctionComputableInPolyTime
    (ProductMachine.encoding (singletonEncoding D) (singletonEncoding D)) .separator (id : D × D → D × D))
  have ha := MachineComposition.comp hsplit (productFirstTotalComputableInPolyTime (singletonEncoding D) (singletonEncoding D))
  have hb := MachineComposition.comp hsplit (productSecondTotalComputableInPolyTime (singletonEncoding D) (singletonEncoding D))
  have hc := productSecondTotalComputableInPolyTime (singletonEncoding (D × D)) (projectionContextEncoding (D := D))
  have hctx := MachineComposition.comp hc (productSecondTotalComputableInPolyTime (constraintEncoding (D := D))
    (ProductMachine.encoding PairTableMachine.indicesEncoding (DomainTableMachine.encoding (D := D))))
  have hxy := MachineComposition.comp hctx (productFirstTotalComputableInPolyTime PairTableMachine.indicesEncoding (DomainTableMachine.encoding (D := D)))
  have hx := MachineComposition.comp hxy (productFirstTotalComputableInPolyTime finEncodingNatBool finEncodingNatBool)
  have hy := MachineComposition.comp hxy (productSecondTotalComputableInPolyTime finEncodingNatBool finEncodingNatBool)
  exact fanoutComputableInPolyTime ProductMachine.Symbol.separator
    (fanoutComputableInPolyTime ProductMachine.Symbol.separator hx ha)
    (fanoutComputableInPolyTime ProductMachine.Symbol.separator hy hb)

noncomputable def allowed (data : (D × D) × ProjectionContext (D := D)) : Bool :=
  PairSupportMachine.consistent (query data) && existsTuple (data.2.1,(data.2.2.2,PairSupportMachine.pinWord (query data)))

noncomputable def allowedComputableInPolyTime :
    TM2ComputableInPolyTime (valueEncoding (D := D)) finEncodingBoolBool allowed := by
  have hq := queryComputableInPolyTime (D := D)
  have hconsistent := MachineComposition.comp hq (PairSupportMachine.consistentComputableInPolyTime (D := D))
  have hpins := MachineComposition.comp hq (PairSupportMachine.pinWordComputableInPolyTime (D := D))
  have hc := productSecondTotalComputableInPolyTime (singletonEncoding (D × D)) (projectionContextEncoding (D := D))
  have hconstraint := MachineComposition.comp hc (productFirstTotalComputableInPolyTime (constraintEncoding (D := D))
    (ProductMachine.encoding PairTableMachine.indicesEncoding (DomainTableMachine.encoding (D := D))))
  have ht := MachineComposition.comp hc (productSecondTotalComputableInPolyTime (constraintEncoding (D := D))
    (ProductMachine.encoding PairTableMachine.indicesEncoding (DomainTableMachine.encoding (D := D))))
  have hd := MachineComposition.comp ht (productSecondTotalComputableInPolyTime PairTableMachine.indicesEncoding (DomainTableMachine.encoding (D := D)))
  have he := MachineComposition.comp (fanoutComputableInPolyTime ProductMachine.Symbol.separator hconstraint
    (fanoutComputableInPolyTime ProductMachine.Symbol.separator hd hpins)) existsTupleComputableInPolyTime
  exact MachineComposition.comp (fanoutComputableInPolyTime ProductMachine.Symbol.separator hconsistent he)
    BooleanListMachine.andComputableInPolyTime

noncomputable def binaryProjection (data : ProjectionContext (D := D)) : Finset (D × D) :=
  ((Finset.univ : Finset (D × D)).toList.filter (fun ab => allowed (ab,data))).toFinset

noncomputable def binaryProjectionComputableInPolyTime :
    TM2ComputableInPolyTime (projectionContextEncoding (D := D)) (DomainTableMachine.elementEncoding (D := D × D)) binaryProjection := by
  have hall := constantEncodedComputableInPolyTime (projectionContextEncoding (D := D))
    (FoldMachine.listEncoding (singletonEncoding (D × D))) (Finset.univ : Finset (D × D)).toList
  have hf := MachineComposition.comp (fanoutComputableInPolyTime ProductMachine.Symbol.separator hall
    (idComputableInPolyTime (projectionContextEncoding (D := D))))
    (ContextFilterMachine.computableInPolyTime (singletonEncoding (D × D)) (projectionContextEncoding (D := D))
      allowed allowedComputableInPolyTime)
  exact MachineComposition.comp hf (DomainTableMachine.collectComputableInPolyTime (D := D × D))

theorem mem_binaryProjection (data : ProjectionContext (D := D)) (ab : D × D) :
    ab∈binaryProjection data ↔ allowed (ab,data)=true := by
  simp only [binaryProjection,List.mem_toFinset,List.mem_filter,Finset.mem_toList,Finset.mem_univ,true_and]

end ImpDichotomy.Complexity.ScopedTableMachine
