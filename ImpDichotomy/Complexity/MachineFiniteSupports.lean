import ImpDichotomy.Complexity.MachineNatSort
import ImpDichotomy.Complexity.MachineNatListEquality
import ImpDichotomy.Complexity.MachineFixedTuples
import ImpDichotomy.Complexity.SparseQueryCoordinateCorrectness
import ImpDichotomy.Complexity.MachineUnitVectors

/-! # Actual enumeration of the paper's bounded supports

Tuple lengths up to the fixed degree are compiled as finite compositions.
Each tuple is deduplicated and sorted by actual binary-natural machines.
A final checked list deduplication preserves the exact coordinate ordering
used by `finiteSupports`, rather than merely an equivalent set of supports.
-/

namespace ImpDichotomy.Complexity.FiniteSupportMachine

open Turing Computability MachineComposition Algorithm Reconstruction

abbrev encoding := FoldMachine.listEncoding finEncodingNatBool
abbrev outputEncoding := FoldMachine.listEncoding encoding

def normalize (xs : List ℕ) : List ℕ := xs.dedup.insertionSort (· ≤ ·)

noncomputable def normalizeComputableInPolyTime :
    TM2ComputableInPolyTime encoding encoding normalize := by
  simpa only [Function.comp_def,normalize] using MachineComposition.comp
    (ListDedupMachine.computableInPolyTime finEncodingNatBool natEqualityComputableInPolyTime)
    NatSortMachine.computableInPolyTime

theorem normalize_eq_sort (xs : List ℕ) : normalize xs=xs.toFinset.sort (· ≤ ·) := by
  have hn : (normalize xs).Nodup := (List.perm_insertionSort (· ≤ ·) xs.dedup).nodup_iff.mpr (List.nodup_dedup xs)
  have h := (List.toFinset_sort (· ≤ ·) hn).mpr (List.sorted_insertionSort (· ≤ ·) xs.dedup)
  have hs : (normalize xs).toFinset=xs.toFinset := by ext x; simp [normalize]
  rw [hs] at h
  exact h.symm

theorem supportData_eq_sorted {n : ℕ} (S : Finset (Fin n)) :
    SparseQueryMachine.supportData S=(S.sort (· ≤ ·)).map Fin.val := by
  apply List.ext_get (by simp [SparseQueryMachine.supportData])
  intro i hi hj
  simp [SparseQueryMachine.supportData,finiteScopeIndex,finiteScopeEnumeration]

theorem supportData_eq_natSort {n : ℕ} (S : Finset (Fin n)) :
    SparseQueryMachine.supportData S=(S.image Fin.val).sort (· ≤ ·) := by
  rw [supportData_eq_sorted]
  simpa only [Finset.map_eq_image] using Finset.map_sort (· ≤ ·) (· ≤ ·)
    (⟨Fin.val,Fin.val_injective⟩ : Fin n ↪ ℕ) S (by intro a _ b _; rfl)

theorem normalize_tuple {n j : ℕ} (a : Fin j → Fin n) :
    normalize (List.ofFn (fun i => (a i).val))=SparseQueryMachine.supportData (tupleSupport a) := by
  rw [normalize_eq_sort,supportData_eq_natSort]
  congr 1
  ext x
  simp [tupleSupport,List.mem_ofFn]

def supports (alphabet : List ℕ) (d : ℕ) : List (List ℕ) :=
  ((FixedTupleMachine.candidates alphabet d).map normalize).dedup

noncomputable def computableInPolyTime (d : ℕ) :
    TM2ComputableInPolyTime encoding outputEncoding (fun alphabet => supports alphabet d) := by
  have ht := FixedTupleMachine.candidatesComputableInPolyTime finEncodingNatBool d
  have hn := encodedListMapComputableInPolyTime encoding encoding normalize normalizeComputableInPolyTime
  have hd := ListDedupMachine.computableInPolyTime encoding NatListEqualityMachine.computableInPolyTime
  simpa only [Function.comp_def,supports] using MachineComposition.comp (MachineComposition.comp ht hn) hd

def fromDeclarations (d : ℕ) (declarations : List Unit) : List (List ℕ) :=
  supports (UnitVectorMachine.indices declarations) d

noncomputable def fromDeclarationsComputableInPolyTime (d : ℕ) :
    TM2ComputableInPolyTime UnitVectorMachine.columnsEncoding outputEncoding (fromDeclarations d) :=
  by
    simpa only [Function.comp_def,fromDeclarations] using
      MachineComposition.comp UnitVectorMachine.indicesComputableInPolyTime (computableInPolyTime d)

theorem normalized_candidates {n : ℕ} (d : ℕ) :
    (FixedTupleMachine.candidates ((List.finRange n).map Fin.val) d).map normalize =
      (supportCandidates n d).map (fun S => SparseQueryMachine.supportData S.val) := by
  rw [FixedTupleMachine.candidates_eq_range,← List.map_coe_finRange (d+1)]
  simp only [List.flatMap_map,List.map_flatMap,supportCandidates]
  congr 1
  funext j
  rw [FixedTupleMachine.tuples_map_local]
  simp only [List.map_map,Function.comp_def,normalize_tuple,boundedTupleSupport]

theorem supportData_injective {n d : ℕ} :
    Function.Injective (fun S : SmallSupport (Fin n) d => SparseQueryMachine.supportData S.val) := by
  intro S T h
  apply Subtype.ext
  have ht := congrArg List.toFinset h
  rw [SparseQueryMachine.supportData_toFinset,SparseQueryMachine.supportData_toFinset] at ht
  exact Finset.image_injective Fin.val_injective ht

theorem supports_finRange {n : ℕ} (d : ℕ) :
    supports ((List.finRange n).map Fin.val) d =
      (finiteSupports n d).map (fun S => SparseQueryMachine.supportData S.val) := by
  rw [supports,normalized_candidates,List.dedup_map_of_injective supportData_injective]
  rfl

theorem fromDeclarations_replicate (n d : ℕ) :
    fromDeclarations d (List.replicate n ()) =
      (finiteSupports n d).map (fun S => SparseQueryMachine.supportData S.val) := by
  rw [fromDeclarations,UnitVectorMachine.indices_replicate,supports_finRange]

end ImpDichotomy.Complexity.FiniteSupportMachine
