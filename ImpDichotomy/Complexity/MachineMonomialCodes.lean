import ImpDichotomy.Complexity.MachineNatSort
import ImpDichotomy.Complexity.MachineNatListEquality
import ImpDichotomy.Complexity.MachineFixedTuples
import ImpDichotomy.Complexity.MachineUnitVectors
import ImpDichotomy.Algorithm.FiniteMonomialIndices

/-! # Actual enumeration of degree-bounded monomial factor words

Sorting keeps repeated factors, and only the final list of whole words is
deduplicated. Tuple lengths are fixed program parameters. The exact output
order is linked to `finiteMonomials`, with binomial cardinality proved below.
-/

namespace ImpDichotomy.Complexity.MonomialCodeMachine

open Turing Computability MachineComposition Algorithm

abbrev wordEncoding := FoldMachine.listEncoding finEncodingNatBool
abbrev outputEncoding := FoldMachine.listEncoding wordEncoding

def words (alphabet : List ℕ) (d : ℕ) : List (List ℕ) :=
  ((FixedTupleMachine.candidates alphabet d).map (List.insertionSort (· ≤ ·))).dedup

noncomputable def wordsComputableInPolyTime (d : ℕ) :
    TM2ComputableInPolyTime wordEncoding outputEncoding (fun alphabet => words alphabet d) := by
  have ht := FixedTupleMachine.candidatesComputableInPolyTime finEncodingNatBool d
  have hs := encodedListMapComputableInPolyTime wordEncoding wordEncoding (List.insertionSort (· ≤ ·)) NatSortMachine.computableInPolyTime
  have hd := ListDedupMachine.computableInPolyTime wordEncoding NatListEqualityMachine.computableInPolyTime
  simpa only [Function.comp_def,words] using MachineComposition.comp (MachineComposition.comp ht hs) hd

def codes (d : ℕ) (decls : List Unit) : List (List ℕ) := words (UnitVectorMachine.indices decls) d

noncomputable def computableInPolyTime (d : ℕ) :
    TM2ComputableInPolyTime UnitVectorMachine.columnsEncoding outputEncoding (codes d) := by
  simpa only [Function.comp_def,codes] using MachineComposition.comp UnitVectorMachine.indicesComputableInPolyTime
    (wordsComputableInPolyTime d)

theorem sorted_candidates {n : ℕ} (d : ℕ) :
    (FixedTupleMachine.candidates ((List.finRange n).map Fin.val) d).map (List.insertionSort (· ≤ ·)) =
      (monomialCandidates n d).map monomialData := by
  rw [FixedTupleMachine.candidates_eq_range,← List.map_coe_finRange (d+1)]
  simp only [List.flatMap_map,List.map_flatMap,monomialCandidates]
  congr 1
  funext j
  rw [FixedTupleMachine.tuples_map_local]
  simp only [List.map_map,Function.comp_def,tupleMonomial_data]

theorem codes_replicate (n d : ℕ) :
    codes d (List.replicate n ())=(finiteMonomials n d).map monomialData := by
  rw [codes,UnitVectorMachine.indices_replicate,words,sorted_candidates,
    List.dedup_map_of_injective monomialData_injective]
  rfl

theorem codes_length (n d : ℕ) : (codes d (List.replicate n ())).length=(n+d).choose d := by
  rw [codes_replicate,List.length_map,finiteMonomials_length]

theorem codes_nodup (d : ℕ) (decls : List Unit) : (codes d decls).Nodup := List.nodup_dedup _

end ImpDichotomy.Complexity.MonomialCodeMachine
