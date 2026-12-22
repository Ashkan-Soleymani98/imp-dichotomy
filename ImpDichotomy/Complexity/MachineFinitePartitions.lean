import ImpDichotomy.Complexity.MachineFiniteEncodedFunction
import ImpDichotomy.Complexity.MachineDomainTables
import ImpDichotomy.CSP.MaximalPartitionEnumeration

/-! # Finite labelled partition symbols and actual transfer machines

There are at most k labels for a fixed k-element domain. Empty padding
preserves every source label while giving one fixed finite alphabet. The
list of variable partitions remains on stacks. Image transfer and its
disjointness check are compiled fixed finite functions, not unit-cost calls.
-/

namespace ImpDichotomy.Complexity.FinitePartitionMachine

open Turing Computability MachineComposition

variable {D : Type} [Fintype D] [DecidableEq D] {k t : ℕ}

abbrev Code (D : Type) (k : ℕ) := Fin k → Finset D
def zero : Code D k := fun _ => ∅
abbrev encoding := singletonEncoding (Code D k)
abbrev pairEncoding := ProductMachine.encoding (encoding (D := D) (k := k)) (DomainTableMachine.elementEncoding (D := D × D))

def pad {A : Finset D} (F : CSP.FinitePartition A t) (_htk : t≤k) : Code D k :=
  fun i => if hi : i.val<t then F.blocks ⟨i.val,hi⟩ else ∅

def images (data : Code D k × Finset (D × D)) : Code D k :=
  fun i => (data.2.filter (fun ab => ab.1∈data.1 i)).image Prod.snd

def check (data : Code D k × Finset (D × D)) : Bool :=
  decide (∀i j : Fin k,i≠j → Disjoint (images data i) (images data j))

noncomputable def imagesComputableInPolyTime :
    TM2ComputableInPolyTime (pairEncoding (D := D) (k := k)) (encoding (D := D) (k := k)) images :=
  FiniteEncodedFunctionMachine.computableInPolyTime _ _ zero zero images

noncomputable def checkComputableInPolyTime :
    TM2ComputableInPolyTime (pairEncoding (D := D) (k := k)) finEncodingBoolBool check :=
  FiniteEncodedFunctionMachine.computableInPolyTime _ _ false false check

omit [Fintype D] in
theorem images_pad {A : Finset D} (F : CSP.FinitePartition A t) (htk : t≤k) (R : Finset (D × D)) :
    images (pad F htk,R)=fun i => if hi : i.val<t then CSP.partitionImages F R ⟨i.val,hi⟩ else ∅ := by
  funext i
  by_cases hi : i.val<t
  · simp only [images,pad,hi,dif_pos,CSP.partitionImages]
  · simp [images,pad,hi]

omit [Fintype D] in
theorem check_pad {A : Finset D} (F : CSP.FinitePartition A t) (htk : t≤k) (R : Finset (D × D)) :
    check (pad F htk,R)=CSP.partitionImagesDisjointCheck F R := by
  apply Bool.eq_iff_iff.mpr
  simp only [check,CSP.partitionImagesDisjointCheck,decide_eq_true_eq,images_pad]
  constructor
  · intro h i j hij
    let i' : Fin k := ⟨i.val,i.isLt.trans_le htk⟩
    let j' : Fin k := ⟨j.val,j.isLt.trans_le htk⟩
    have hne : i'≠j' := fun he => hij (Fin.ext (congrArg (fun z : Fin k => z.val) he))
    have hh:=h i' j' hne
    simpa only [i',j',dif_pos i.isLt,dif_pos j.isLt] using hh
  · intro h i j hij
    by_cases hi : i.val<t
    · by_cases hj : j.val<t
      · simp only [dif_pos hi,dif_pos hj]
        exact h ⟨i.val,hi⟩ ⟨j.val,hj⟩ (fun he => hij (Fin.ext (congrArg (fun z : Fin t => z.val) he)))
      · simp only [dif_pos hi,dif_neg hj]
        exact disjoint_bot_right
    · simp only [dif_neg hi]
      exact disjoint_bot_left

omit [Fintype D] in
theorem pad_push {A B : Finset D} (F : CSP.FinitePartition A t) (htk : t≤k) (R : Finset (D × D))
    (hR : ∀ab∈R,ab.1∈A ∧ ab.2∈B) (hl : ∀a∈A,∃b,(a,b)∈R) (hr : ∀b∈B,∃a,(a,b)∈R)
    (hc : CSP.partitionImagesDisjointCheck F R=true) :
    pad (CSP.pushPartition F R hR hl hr hc) htk=images (pad F htk,R) := by
  rw [images_pad]
  rfl

def rootCodes {m : ℕ} (domain : D ≃ Fin k) (w : (Fin m → D) → D) (A : Finset D) : List (Code D k) :=
  (CSP.CongruenceCodes.maximalRootPartitions domain w A).map (fun p => pad p.partition
    (p.number_le_card.trans (by simpa only [Fintype.card_congr domain,Fintype.card_fin] using Finset.card_le_univ A)))

noncomputable def rootCodesComputableInPolyTime {m : ℕ} (domain : D ≃ Fin k) (w : (Fin m → D) → D) :
    TM2ComputableInPolyTime (DomainTableMachine.elementEncoding (D := D))
      (FoldMachine.listEncoding (encoding (D := D) (k := k))) (rootCodes domain w) :=
  finiteInputFunctionComputableInPolyTime (FoldMachine.listEncoding (encoding (D := D) (k := k))) .separator (rootCodes domain w)

theorem rootCodes_length_le {m : ℕ} (domain : D ≃ Fin k) (w : (Fin m → D) → D) (A : Finset D) :
    (rootCodes domain w A).length≤2^(k*k) := by
  simpa only [rootCodes,List.length_map] using CSP.CongruenceCodes.maximalRootPartitions_length_le domain w A

end ImpDichotomy.Complexity.FinitePartitionMachine
