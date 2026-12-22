import ImpDichotomy.CSP.ArcConsistency

/-!
# Finite partition propagation along actual binary relations

The images of all blocks of a partition cover the target domain in a
subdirect relation. If those images are disjoint, they form a partition with
the same number of nonempty blocks. This is the concrete test and transfer in
lines 9--15 of Zhuk's CheckIrreducibility. Every block is strictly smaller than
its domain when at least two blocks occur. No recursive solver is assumed.
-/

namespace ImpDichotomy.CSP

variable {D E : Type} [DecidableEq D] [DecidableEq E] {t : ℕ}

structure FinitePartition (A : Finset D) (t : ℕ) where
  blocks : Fin t → Finset D
  subset : ∀ i, blocks i ⊆ A
  cover : ∀ a ∈ A, ∃ i, a ∈ blocks i
  nonempty : ∀ i, (blocks i).Nonempty
  disjoint : Pairwise (fun i j => Disjoint (blocks i) (blocks j))

namespace FinitePartition

variable {A : Finset D} (F : FinitePartition A t)

omit [DecidableEq D] in
theorem unique_block {i j : Fin t} {a : D} (hi : a ∈ F.blocks i) (hj : a ∈ F.blocks j) : i = j := by
  by_contra hne
  exact (Finset.disjoint_left.mp (F.disjoint hne)) hi hj

def classesContaining (a : D) : Finset (Fin t) := Finset.univ.filter (fun i => a ∈ F.blocks i)

theorem classesContaining_nonempty (a : D) (ha : a ∈ A) : (F.classesContaining a).Nonempty := by
  obtain ⟨i, hi⟩ := F.cover a ha
  exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩⟩

/-- A computable class index, with uniqueness established by disjointness. -/
def classOf (a : D) (ha : a ∈ A) : Fin t :=
  (F.classesContaining a).min' (F.classesContaining_nonempty a ha)

theorem mem_classOf (a : D) (ha : a ∈ A) : a ∈ F.blocks (F.classOf a ha) := by
  have h := Finset.min'_mem (F.classesContaining a) (F.classesContaining_nonempty a ha)
  exact (Finset.mem_filter.mp h).2

theorem classOf_eq {a : D} (ha : a ∈ A) {i : Fin t} (hi : a ∈ F.blocks i) : F.classOf a ha = i :=
  F.unique_block (F.mem_classOf a ha) hi

omit [DecidableEq D] in
theorem block_card_lt (ht : 2 ≤ t) (i : Fin t) : (F.blocks i).card < A.card := by
  have hex : ∃ j : Fin t, i ≠ j := by
    by_cases hi : i.val = 0
    · refine ⟨⟨1, by omega⟩, ?_⟩
      intro h
      have hval := congrArg Fin.val h
      change i.val = 1 at hval
      omega
    · exact ⟨⟨0, by omega⟩, fun h => hi (congrArg Fin.val h)⟩
  obtain ⟨j, hij⟩ := hex
  obtain ⟨a, ha⟩ := F.nonempty j
  apply Finset.card_lt_card
  apply Finset.ssubset_iff_subset_ne.mpr
  refine ⟨F.subset i, ?_⟩
  intro heq
  have hai : a ∈ F.blocks i := heq.symm ▸ F.subset j ha
  exact (Finset.disjoint_left.mp (F.disjoint hij)) hai ha

end FinitePartition

def partitionImages {A : Finset D} (F : FinitePartition A t) (R : Finset (D × E)) :
    Fin t → Finset E := fun i => (R.filter (fun ab => ab.1 ∈ F.blocks i)).image Prod.snd

theorem mem_partitionImages {A : Finset D} (F : FinitePartition A t) (R : Finset (D × E))
    (i : Fin t) (b : E) :
    b ∈ partitionImages F R i ↔ ∃ a ∈ F.blocks i, (a, b) ∈ R := by
  simp only [partitionImages, Finset.mem_image, Finset.mem_filter]
  constructor
  · rintro ⟨⟨a, c⟩, ⟨hab, ha⟩, hcb⟩
    exact ⟨a, ha, hcb ▸ hab⟩
  · rintro ⟨a, ha, hab⟩
    exact ⟨(a, b), ⟨hab, ha⟩, rfl⟩

def partitionImagesDisjointCheck {A : Finset D} (F : FinitePartition A t)
    (R : Finset (D × E)) : Bool :=
  decide (∀ i j : Fin t, i ≠ j → Disjoint (partitionImages F R i) (partitionImages F R j))

theorem partitionImagesDisjointCheck_iff {A : Finset D} (F : FinitePartition A t)
    (R : Finset (D × E)) :
    partitionImagesDisjointCheck F R = true ↔
      Pairwise (fun i j => Disjoint (partitionImages F R i) (partitionImages F R j)) := by
  simp only [partitionImagesDisjointCheck, decide_eq_true_eq]
  rfl

/-- The target blocks retain the original labels, exactly as in the
partition-propagation loop. All existence witnesses below are proofs only. -/
def pushPartition {A : Finset D} {B : Finset E} (F : FinitePartition A t) (R : Finset (D × E))
    (hR : ∀ ab ∈ R, ab.1 ∈ A ∧ ab.2 ∈ B)
    (hleft : ∀ a ∈ A, ∃ b, (a, b) ∈ R) (hright : ∀ b ∈ B, ∃ a, (a, b) ∈ R)
    (hdisjoint : partitionImagesDisjointCheck F R = true) : FinitePartition B t where
  blocks := partitionImages F R
  subset := by
    intro i b hb
    obtain ⟨a, ha, hab⟩ := (mem_partitionImages F R i b).mp hb
    exact (hR (a, b) hab).2
  cover := by
    intro b hb
    obtain ⟨a, hab⟩ := hright b hb
    obtain ⟨i, hi⟩ := F.cover a (hR (a, b) hab).1
    exact ⟨i, (mem_partitionImages F R i b).mpr ⟨a, hi, hab⟩⟩
  nonempty := by
    intro i
    obtain ⟨a, ha⟩ := F.nonempty i
    obtain ⟨b, hab⟩ := hleft a (F.subset i ha)
    exact ⟨b, (mem_partitionImages F R i b).mpr ⟨a, ha, hab⟩⟩
  disjoint := (partitionImagesDisjointCheck_iff F R).mp hdisjoint

theorem pushPartition_pair_sameClass {A : Finset D} {B : Finset E}
    (F : FinitePartition A t) (R : Finset (D × E))
    (hR : ∀ ab ∈ R, ab.1 ∈ A ∧ ab.2 ∈ B)
    (hleft : ∀ a ∈ A, ∃ b, (a, b) ∈ R) (hright : ∀ b ∈ B, ∃ a, (a, b) ∈ R)
    (hdisjoint : partitionImagesDisjointCheck F R = true) {a : D} {b : E}
    (hab : (a, b) ∈ R) :
    F.classOf a (hR _ hab).1 =
      (pushPartition F R hR hleft hright hdisjoint).classOf b (hR _ hab).2 := by
  symm
  apply FinitePartition.classOf_eq
  exact (mem_partitionImages F R _ b).mpr ⟨a, F.mem_classOf a _, hab⟩

theorem pushPartition_block_card_lt {A : Finset D} {B : Finset E}
    (F : FinitePartition A t) (R : Finset (D × E))
    (hR : ∀ ab ∈ R, ab.1 ∈ A ∧ ab.2 ∈ B)
    (hleft : ∀ a ∈ A, ∃ b, (a, b) ∈ R) (hright : ∀ b ∈ B, ∃ a, (a, b) ∈ R)
    (hdisjoint : partitionImagesDisjointCheck F R = true) (ht : 2 ≤ t) (i : Fin t) :
    ((pushPartition F R hR hleft hright hdisjoint).blocks i).card < B.card :=
  FinitePartition.block_card_lt _ ht i

end ImpDichotomy.CSP
