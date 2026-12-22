import ImpDichotomy.CSP.CongruenceEnumeration

/-!
# Computable labelled blocks of a congruence code

The actual domain alphabet supplies all rows of the equivalence relation;
deduplicating those finite rows gives its nonempty equivalence classes.
Their list positions are the labels used by partition propagation. No quotient
enumeration or chosen representative is a computational input.
-/

namespace ImpDichotomy.CSP.CongruenceCodes

open Algebra Algorithm

variable {D : Type} [DecidableEq D] {k m : ℕ}

def block (A : Finset D) (r : Code D) (a : D) : Finset D := A.filter (fun b => r a b)

@[simp] theorem mem_block (A : Finset D) (r : Code D) (a b : D) :
    b ∈ block A r a ↔ b ∈ A ∧ r a b = true := Finset.mem_filter

theorem block_eq_of_related (w : (Fin m → D) → D) (A : Finset D) (r : Code D)
    (hr : Valid w A r) {a b : D} (ha : a ∈ A) (hb : b ∈ A) (hab : r a b = true) :
    block A r a = block A r b := by
  ext z
  simp only [mem_block]
  constructor
  · rintro ⟨hz, haz⟩
    exact ⟨hz, hr.2.2.1 b hb a ha z hz (hr.2.1 a ha b hb hab) haz⟩
  · rintro ⟨hz, hbz⟩
    exact ⟨hz, hr.2.2.1 a ha b hb z hz hab hbz⟩

theorem block_common_related (w : (Fin m → D) → D) (A : Finset D) (r : Code D)
    (hr : Valid w A r) {a x y : D} (ha : a ∈ A)
    (hx : x ∈ block A r a) (hy : y ∈ block A r a) : r x y = true := by
  obtain ⟨hxA, hax⟩ := (mem_block A r a x).mp hx
  obtain ⟨hyA, hay⟩ := (mem_block A r a y).mp hy
  exact hr.2.2.1 x hxA a ha y hyA (hr.2.1 a ha x hxA hax) hay

def classBlocks (domain : D ≃ Fin k) (A : Finset D) (r : Code D) : List (Finset D) :=
  (((finiteDomainAlphabet domain).filter (fun a => a ∈ A)).map (block A r)).dedup

theorem mem_classBlocks_iff (domain : D ≃ Fin k) (A : Finset D) (r : Code D) (B : Finset D) :
    B ∈ classBlocks domain A r ↔ ∃ a ∈ A, block A r a = B := by
  constructor
  · intro h
    obtain ⟨a, ha, heq⟩ := List.mem_map.mp (List.mem_dedup.mp h)
    exact ⟨a, of_decide_eq_true (List.mem_filter.mp ha).2, heq⟩
  · rintro ⟨a, ha, rfl⟩
    apply List.mem_dedup.mpr
    exact List.mem_map.mpr ⟨a, List.mem_filter.mpr
      ⟨finiteDomainAlphabet_complete domain a, by simpa only [decide_eq_true_eq] using ha⟩, rfl⟩

theorem classBlocks_nodup (domain : D ≃ Fin k) (A : Finset D) (r : Code D) :
    (classBlocks domain A r).Nodup := List.nodup_dedup _

def classPartition (domain : D ≃ Fin k) (w : (Fin m → D) → D) (A : Finset D)
    (r : Code D) (hr : Valid w A r) : FinitePartition A (classBlocks domain A r).length where
  blocks i := (classBlocks domain A r).get i
  subset := by
    intro i
    obtain ⟨a, ha, heq⟩ := (mem_classBlocks_iff domain A r _).mp (List.get_mem _ i)
    rw [← heq]
    exact Finset.filter_subset _ _
  cover := by
    intro a ha
    have hmem : block A r a ∈ classBlocks domain A r :=
      (mem_classBlocks_iff domain A r _).mpr ⟨a, ha, rfl⟩
    obtain ⟨i, hi⟩ := List.mem_iff_get.mp hmem
    refine ⟨i, ?_⟩
    rw [hi]
    exact (mem_block A r a a).mpr ⟨ha, hr.1 a ha⟩
  nonempty := by
    intro i
    obtain ⟨a, ha, heq⟩ := (mem_classBlocks_iff domain A r _).mp (List.get_mem _ i)
    rw [← heq]
    exact ⟨a, (mem_block A r a a).mpr ⟨ha, hr.1 a ha⟩⟩
  disjoint := by
    intro i j hij
    apply Finset.disjoint_left.mpr
    intro z hzi hzj
    obtain ⟨a, ha, hea⟩ := (mem_classBlocks_iff domain A r _).mp (List.get_mem _ i)
    obtain ⟨b, hb, heb⟩ := (mem_classBlocks_iff domain A r _).mp (List.get_mem _ j)
    have haz := (mem_block A r a z).mp (hea.symm ▸ hzi)
    have hbz := (mem_block A r b z).mp (heb.symm ▸ hzj)
    have hab : r a b = true := hr.2.2.1 a ha z haz.1 b hb haz.2 (hr.2.1 b hb z hbz.1 hbz.2)
    have heq : (classBlocks domain A r).get i = (classBlocks domain A r).get j :=
      hea.symm.trans ((block_eq_of_related w A r hr ha hb hab).trans heb)
    exact hij ((List.nodup_iff_injective_get.mp (classBlocks_nodup domain A r)) heq)

theorem classPartition_sameClass_iff (domain : D ≃ Fin k) (w : (Fin m → D) → D)
    (A : Finset D) (r : Code D) (hr : Valid w A r) (a b : D) (ha : a ∈ A) (hb : b ∈ A) :
    (classPartition domain w A r hr).classOf a ha = (classPartition domain w A r hr).classOf b hb ↔
      r a b = true := by
  let F := classPartition domain w A r hr
  constructor
  · intro heq
    have hai := F.mem_classOf a ha
    have hbi := F.mem_classOf b hb
    rw [← heq] at hbi
    obtain ⟨c, hc, hrow⟩ := (mem_classBlocks_iff domain A r _).mp
      (List.get_mem _ (F.classOf a ha))
    exact block_common_related w A r hr hc (hrow.symm ▸ hai) (hrow.symm ▸ hbi)
  · intro hab
    have hmem : block A r a ∈ classBlocks domain A r :=
      (mem_classBlocks_iff domain A r _).mpr ⟨a, ha, rfl⟩
    obtain ⟨i, hi⟩ := List.mem_iff_get.mp hmem
    have hai : a ∈ F.blocks i := by rw [show F.blocks i = block A r a from hi]; exact (mem_block A r a a).mpr ⟨ha, hr.1 a ha⟩
    have hbi : b ∈ F.blocks i := by rw [show F.blocks i = block A r a from hi]; exact (mem_block A r a b).mpr ⟨hb, hab⟩
    exact (F.classOf_eq ha hai).trans (F.classOf_eq hb hbi).symm

theorem classBlocks_two_le_of_proper (domain : D ≃ Fin k) (w : (Fin m → D) → D)
    (A : Finset D) (r : Code D) (hr : Valid w A r) (hproper : Proper A r) :
    2 ≤ (classBlocks domain A r).length := by
  obtain ⟨a, ha, b, hb, hab⟩ := hproper
  let F := classPartition domain w A r hr
  have hne : F.classOf a ha ≠ F.classOf b hb := by
    intro heq
    have hrel := (classPartition_sameClass_iff domain w A r hr a b ha hb).mp heq
    rw [hab] at hrel
    exact Bool.false_ne_true hrel
  by_contra hsmall
  have hi := (F.classOf a ha).isLt
  have hj := (F.classOf b hb).isLt
  apply hne
  apply Fin.ext
  omega

theorem classBlocks_length_le_card (domain : D ≃ Fin k) (w : (Fin m → D) → D)
    (A : Finset D) (r : Code D) (hr : Valid w A r) : (classBlocks domain A r).length ≤ A.card := by
  let F := classPartition domain w A r hr
  have hsurj : Function.Surjective (fun a : A => F.classOf a.val a.property) := by
    intro i
    obtain ⟨a, ha⟩ := F.nonempty i
    exact ⟨⟨a, F.subset i ha⟩, F.classOf_eq _ ha⟩
  simpa only [Fintype.card_fin, Fintype.card_coe] using Fintype.card_le_of_surjective _ hsurj

end ImpDichotomy.CSP.CongruenceCodes
