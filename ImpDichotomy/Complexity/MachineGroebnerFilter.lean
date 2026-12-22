import ImpDichotomy.Complexity.MachineMonomialMatrix
import ImpDichotomy.Complexity.MachineReducedRowReduction
import ImpDichotomy.Algorithm.ReducedGroebnerCharacterization

/-! # Actual divisibility-minimal pivot filtering

Every candidate is compared with the explicitly stored pivot list. Binary
column indices are resolved by checked dynamic list lookup, and multiplicity
comparisons use the actual factor-word count machine.
-/

namespace ImpDichotomy.Complexity.GroebnerFilterMachine

open Turing Computability MachineComposition Algorithm LinearAlgebra
open MonomialMatrixMachine

def lookupWord (pair : ℕ × Catalogue) : Word := pair.2[pair.1]?.getD []

noncomputable def lookupWordComputableInPolyTime :
    TM2ComputableInPolyTime (ProductMachine.encoding finEncodingNatBool catalogueEncoding) wordEncoding lookupWord := by
  have hi := MachineComposition.comp (productSwapComputableInPolyTime finEncodingNatBool catalogueEncoding)
    (ListIndexMachine.computableInPolyTime wordEncoding)
  simpa only [Function.comp_def,lookupWord] using MachineComposition.comp hi (optionGetDComputableInPolyTime wordEncoding [])

def other (pair : RowInsertionMachine.PivotData × (RowInsertionMachine.PivotData × Catalogue)) : Bool :=
  if pair.1.1=pair.2.1.1 then true else
    !NatCountMachine.divides (lookupWord (pair.1.1,pair.2.2),lookupWord (pair.2.1.1,pair.2.2))

noncomputable def otherComputableInPolyTime :
    TM2ComputableInPolyTime (ProductMachine.encoding RowInsertionMachine.pivotEncoding
      (ProductMachine.encoding RowInsertionMachine.pivotEncoding catalogueEncoding)) finEncodingBoolBool other := by
  let ec := ProductMachine.encoding RowInsertionMachine.pivotEncoding catalogueEncoding
  let ein := ProductMachine.encoding RowInsertionMachine.pivotEncoding ec
  have ha := productFirstTotalComputableInPolyTime RowInsertionMachine.pivotEncoding ec
  have hi := MachineComposition.comp ha (productFirstTotalComputableInPolyTime finEncodingNatBool RationalRowMachine.encoding)
  have hc := productSecondTotalComputableInPolyTime RowInsertionMachine.pivotEncoding ec
  have hb := MachineComposition.comp hc (productFirstTotalComputableInPolyTime RowInsertionMachine.pivotEncoding catalogueEncoding)
  have hj := MachineComposition.comp hb (productFirstTotalComputableInPolyTime finEncodingNatBool RationalRowMachine.encoding)
  have hw := MachineComposition.comp hc (productSecondTotalComputableInPolyTime RowInsertionMachine.pivotEncoding catalogueEncoding)
  have heq := MachineComposition.comp (fanoutComputableInPolyTime ProductMachine.Symbol.separator hi hj) natEqualityComputableInPolyTime
  have hx := MachineComposition.comp (fanoutComputableInPolyTime ProductMachine.Symbol.separator hi hw) lookupWordComputableInPolyTime
  have hy := MachineComposition.comp (fanoutComputableInPolyTime ProductMachine.Symbol.separator hj hw) lookupWordComputableInPolyTime
  have hdiv := MachineComposition.comp (fanoutComputableInPolyTime ProductMachine.Symbol.separator hx hy) NatCountMachine.dividesComputableInPolyTime
  have hn := MachineComposition.comp hdiv booleanNotComputableInPolyTime
  simpa only [Function.comp_def,other,decide_eq_true_eq,ein,ec] using ConditionalMachine.branchComputableInPolyTime
    ein finEncodingBoolBool .separator heq (constantEncodedComputableInPolyTime ein finEncodingBoolBool true) hn

def keep (pair : RowInsertionMachine.PivotData × (List RowInsertionMachine.PivotData × Catalogue)) : Bool :=
  pair.2.1.all (fun c => other (c,(pair.1,pair.2.2)))

noncomputable def keepComputableInPolyTime :
    TM2ComputableInPolyTime (ProductMachine.encoding RowInsertionMachine.pivotEncoding
      (ProductMachine.encoding RowInsertionMachine.basisEncoding catalogueEncoding)) finEncodingBoolBool keep := by
  let ec := ProductMachine.encoding RowInsertionMachine.basisEncoding catalogueEncoding
  have hb := productFirstTotalComputableInPolyTime RowInsertionMachine.pivotEncoding ec
  have hc := productSecondTotalComputableInPolyTime RowInsertionMachine.pivotEncoding ec
  have hs := MachineComposition.comp hc (productFirstTotalComputableInPolyTime RowInsertionMachine.basisEncoding catalogueEncoding)
  have hw := MachineComposition.comp hc (productSecondTotalComputableInPolyTime RowInsertionMachine.basisEncoding catalogueEncoding)
  exact MachineComposition.comp (fanoutComputableInPolyTime ProductMachine.Symbol.separator hs
    (fanoutComputableInPolyTime ProductMachine.Symbol.separator hb hw))
    (ContextBooleanScanMachine.allComputableInPolyTime RowInsertionMachine.pivotEncoding
      (ProductMachine.encoding RowInsertionMachine.pivotEncoding catalogueEncoding) other otherComputableInPolyTime)

def filter (pair : List RowInsertionMachine.PivotData × Catalogue) : List RowInsertionMachine.PivotData :=
  pair.1.filter (fun b => keep (b,pair))

noncomputable def computableInPolyTime :
    TM2ComputableInPolyTime (ProductMachine.encoding RowInsertionMachine.basisEncoding catalogueEncoding)
      RowInsertionMachine.basisEncoding filter := by
  let ec := ProductMachine.encoding RowInsertionMachine.basisEncoding catalogueEncoding
  have hs := fanoutComputableInPolyTime ProductMachine.Symbol.separator
    (productFirstTotalComputableInPolyTime RowInsertionMachine.basisEncoding catalogueEncoding) (idComputableInPolyTime ec)
  exact MachineComposition.comp hs (ContextFilterMachine.computableInPolyTime RowInsertionMachine.pivotEncoding ec keep keepComputableInPolyTime)

theorem lookupWord_catalogue {n d M : ℕ} (e : Fin M ≃ BoundedMonomial (Fin n) d) (i : Fin M) :
    lookupWord (i.val,catalogue e)=monomialData (e i) := by simp [lookupWord,catalogue,i.isLt]

theorem other_canonical {n d M : ℕ} (e : Fin M ≃ BoundedMonomial (Fin n) d) (b c : PivotRow M) :
    other (RowInsertionMachine.canonicalPivot c,(RowInsertionMachine.canonicalPivot b,catalogue e))=true ↔
      (e c.pivot).val≤(e b.pivot).val → b.pivot=c.pivot := by
  simp only [other,RowInsertionMachine.canonicalPivot,lookupWord_catalogue]
  by_cases heq:c.pivot=b.pivot
  · simp [heq]
  · have hv:c.pivot.val≠b.pivot.val := fun h => heq (Fin.ext h)
    simp only [hv,↓reduceIte,Bool.not_eq_true',Ne.symm heq,imp_false]
    rw [Bool.eq_false_iff]
    exact not_congr (monomialData_divides (e c.pivot) (e b.pivot))

theorem keep_canonical {n d M : ℕ} (e : Fin M ≃ BoundedMonomial (Fin n) d)
    (bs : List (PivotRow M)) (b : PivotRow M) :
    keep (RowInsertionMachine.canonicalPivot b,(RowInsertionMachine.canonicalBasis bs,catalogue e))=true ↔
      Groebner.KeepPivot e bs b := by
  simp only [keep,RowInsertionMachine.canonicalBasis,List.all_eq_true,List.forall_mem_map,other_canonical,Groebner.KeepPivot]

def retainedPivots {n d M : ℕ} (e : Fin M ≃ BoundedMonomial (Fin n) d) (bs : List (PivotRow M)) : List (PivotRow M) :=
  bs.filter (fun b => keep (RowInsertionMachine.canonicalPivot b,(RowInsertionMachine.canonicalBasis bs,catalogue e)))

theorem mem_retainedPivots {n d M : ℕ} (e : Fin M ≃ BoundedMonomial (Fin n) d) (bs : List (PivotRow M)) (b : PivotRow M) :
    b ∈ retainedPivots e bs ↔ b ∈ bs ∧ Groebner.KeepPivot e bs b := by
  simp only [retainedPivots,List.mem_filter,keep_canonical]

theorem filter_canonical {n d M : ℕ} (e : Fin M ≃ BoundedMonomial (Fin n) d) (bs : List (PivotRow M)) :
    filter (RowInsertionMachine.canonicalBasis bs,catalogue e)=
      RowInsertionMachine.canonicalBasis (retainedPivots e bs) := by
  simp only [filter,RowInsertionMachine.canonicalBasis,List.filter_map,retainedPivots,Function.comp_def]

end ImpDichotomy.Complexity.GroebnerFilterMachine
