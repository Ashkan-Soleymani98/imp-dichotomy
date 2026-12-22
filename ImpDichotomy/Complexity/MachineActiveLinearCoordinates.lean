import ImpDichotomy.Complexity.LinearEquationPrimePalette
import ImpDichotomy.Complexity.MachineIndexShift

/-!
# Actual per-prime active quotient coordinates

Only coordinates of the selected prime in each variable's literal chosen
quotient witness are declared. Empty or nonclosed current subsets have an
empty dictionary entry. The variable index and domain array remain on
stacks, and global indices are computed by actual binary multiplication.
-/

namespace ImpDichotomy.Complexity.ActiveLinearCoordinateMachine

open Turing Computability MachineComposition Algebra LinearKernelWitnessCatalogue

variable {D : Type} [Fintype D] [DecidableEq D] {m : ℕ}

noncomputable def localCoordinates (w : (Fin m → D) → D) (hm : 2 ≤ m) (p : ℕ) (S : Finset D) : List ℕ := by
  classical
  exact if h : IsSubuniverse w (S : Set D) ∧ S.Nonempty then
    ((List.finRange (witness w hm ⟨S,h⟩).dimension).filter
      (fun j => decide ((witness w hm ⟨S,h⟩).prime j=p))).map Fin.val
    else []

noncomputable def localCoordinatesComputableInPolyTime (w : (Fin m → D) → D) (hm : 2 ≤ m) (p : ℕ) :
    TM2ComputableInPolyTime (DomainTableMachine.elementEncoding (D := D)) UnboundedParserMachine.natListEncoding
      (localCoordinates w hm p) :=
  finiteInputFunctionComputableInPolyTime UnboundedParserMachine.natListEncoding .separator (localCoordinates w hm p)

theorem localCoordinates_good (w : (Fin m → D) → D) (hm : 2 ≤ m) (p : ℕ) (S : GoodSubset w) :
    localCoordinates w hm p S.val=
      ((List.finRange (witness w hm S).dimension).filter (fun j => decide ((witness w hm S).prime j=p))).map Fin.val := by
  classical
  rw [localCoordinates,dif_pos S.property]

theorem localCoordinates_mem (w : (Fin m → D) → D) (hm : 2 ≤ m) (p : ℕ) (S : GoodSubset w)
    (j : Fin (witness w hm S).dimension) (hj : (witness w hm S).prime j=p) :
    j.val∈localCoordinates w hm p S.val := by
  rw [localCoordinates_good]
  exact List.mem_map.mpr ⟨j,List.mem_filter.mpr ⟨List.mem_finRange _,by simpa using hj⟩,rfl⟩

theorem localCoordinates_lt (w : (Fin m → D) → D) (hm : 2 ≤ m) (p : ℕ) (S : Finset D)
    {j : ℕ} (hj : j∈localCoordinates w hm p S) : j<blockWidth w hm := by
  classical
  unfold localCoordinates at hj
  split_ifs at hj with h
  · obtain ⟨i,_,rfl⟩:=List.mem_map.mp hj
    exact i.isLt.trans_le (dimension_le_blockWidth w hm ⟨S,h⟩)
  · simp at hj

theorem localCoordinates_nodup (w : (Fin m → D) → D) (hm : 2 ≤ m) (p : ℕ) (S : Finset D) :
    (localCoordinates w hm p S).Nodup := by
  classical
  unfold localCoordinates
  split_ifs with h
  · exact ((List.nodup_finRange _).filter _).map Fin.val_injective
  · exact List.nodup_nil

noncomputable def entry (w : (Fin m → D) → D) (hm : 2 ≤ m) (p : ℕ)
    (data : ℕ × List (Finset D)) : List ℕ :=
  IndexShiftMachine.indices (localCoordinates w hm p (DomainTableMachine.lookup data),data.1*blockWidth w hm)

noncomputable def entryComputableInPolyTime (w : (Fin m → D) → D) (hm : 2 ≤ m) (p : ℕ) :
    TM2ComputableInPolyTime (ProductMachine.encoding finEncodingNatBool (DomainTableMachine.encoding (D := D)))
      UnboundedParserMachine.natListEncoding (entry w hm p) := by
  let ein:=ProductMachine.encoding finEncodingNatBool (DomainTableMachine.encoding (D := D))
  have hx:=productFirstTotalComputableInPolyTime finEncodingNatBool (DomainTableMachine.encoding (D := D))
  have hw:=constantEncodedComputableInPolyTime ein finEncodingNatBool (blockWidth w hm)
  have hmul:=MachineComposition.comp (fanoutComputableInPolyTime ProductMachine.Symbol.separator hx hw)
    (MachineComposition.comp RawFractionMachine.natPairAdapter natMultiplicationComputableInPolyTime)
  have hlocal:=MachineComposition.comp DomainTableMachine.lookupComputableInPolyTime (localCoordinatesComputableInPolyTime w hm p)
  exact MachineComposition.comp (fanoutComputableInPolyTime ProductMachine.Symbol.separator hlocal hmul) IndexShiftMachine.indicesComputableInPolyTime

noncomputable def columns (w : (Fin m → D) → D) (hm : 2 ≤ m) (p : ℕ)
    (raw : ScopedInstanceMachine.Data (D := D)) : List ℕ :=
  raw.1.flatMap (fun x => entry w hm p (x,raw.2.1))

noncomputable def columnsComputableInPolyTime (w : (Fin m → D) → D) (hm : 2 ≤ m) (p : ℕ) :
    TM2ComputableInPolyTime (ScopedInstanceMachine.encoding (D := D)) UnboundedParserMachine.natListEncoding (columns w hm p) := by
  have hv:=productFirstTotalComputableInPolyTime FiniteSupportMachine.encoding
    (ProductMachine.encoding (DomainTableMachine.encoding (D := D)) (PartitionEdgeMachine.constraintsEncoding (D := D)))
  have hd:=MachineComposition.comp
    (productSecondTotalComputableInPolyTime FiniteSupportMachine.encoding
      (ProductMachine.encoding (DomainTableMachine.encoding (D := D)) (PartitionEdgeMachine.constraintsEncoding (D := D))))
    (productFirstTotalComputableInPolyTime (DomainTableMachine.encoding (D := D)) (PartitionEdgeMachine.constraintsEncoding (D := D)))
  have hmap:=MachineComposition.comp (fanoutComputableInPolyTime ProductMachine.Symbol.separator hv hd)
    (encodedListMapWithContextComputableInPolyTime finEncodingNatBool UnboundedParserMachine.natListEncoding
      (DomainTableMachine.encoding (D := D)) (entry w hm p) (entryComputableInPolyTime w hm p))
  simpa only [Function.comp_def,columns,List.flatMap_def] using
    MachineComposition.comp hmap (ListFlattenMachine.computableInPolyTime finEncodingNatBool)

theorem mem_entry (w : (Fin m → D) → D) (hm : 2 ≤ m) (p x : ℕ) (domains : List (Finset D))
    {j : ℕ} (hj : j∈localCoordinates w hm p (DomainTableMachine.lookup (x,domains))) :
    x*blockWidth w hm+j∈entry w hm p (x,domains) :=
  List.mem_map.mpr ⟨j,hj,rfl⟩

end ImpDichotomy.Complexity.ActiveLinearCoordinateMachine
