import ImpDichotomy.CSP.CongruencePartitions

/-!
# Actual root partitions for the irreducibility checker

Each enumerated record contains a checked maximal proper congruence code and
its computed labelled nonempty classes. Completeness ranges over actual
maximal proper congruences, with no supplied root-partition list premise.
-/

namespace ImpDichotomy.CSP.CongruenceCodes

open Algebra

variable {D : Type} [DecidableEq D] {k m : ℕ}

structure MaximalPartition (w : (Fin m → D) → D) (A : Finset D) where
  code : Code D
  maximal : MaximalProper w A code
  number : ℕ
  partition : FinitePartition A number
  two_le : 2 ≤ number
  number_le_card : number ≤ A.card
  same_class : ∀ a b : D, ∀ ha : a ∈ A, ∀ hb : b ∈ A,
    partition.classOf a ha = partition.classOf b hb ↔ code a b = true

def MaximalPartition.congruence {w : (Fin m → D) → D} {A : Finset D}
    (p : MaximalPartition w A) (hA : IsSubuniverse w (A : Set D)) :
    OperationCongruence (restrictedOperation hA) :=
  CongruenceCodes.congruence w A hA p.code p.maximal.1

theorem MaximalPartition.congruence_maximal {w : (Fin m → D) → D} {A : Finset D}
    (p : MaximalPartition w A) (hA : IsSubuniverse w (A : Set D)) :
    (p.congruence hA).IsMaximalProper :=
  (maximalProper_iff_congruence w A hA p.code p.maximal.1).mp p.maximal

theorem MaximalPartition.related_iff_same_class {w : (Fin m → D) → D} {A : Finset D}
    (p : MaximalPartition w A) (hA : IsSubuniverse w (A : Set D)) (a b : A) :
    (p.congruence hA).setoid.r a b ↔ p.partition.classOf a.val a.property = p.partition.classOf b.val b.property :=
  (p.same_class a.val b.val a.property b.property).symm

theorem MaximalPartition.block_card_lt {w : (Fin m → D) → D} {A : Finset D}
    (p : MaximalPartition w A) (i : Fin p.number) : (p.partition.blocks i).card < A.card :=
  p.partition.block_card_lt p.two_le i

/-- Every actual recursive class restriction retains the original idempotent
polymorphism, rather than merely forming a partition of the carrier. -/
theorem MaximalPartition.block_isSubuniverse {w : (Fin m → D) → D} {A : Finset D}
    (p : MaximalPartition w A) (hA : IsSubuniverse w (A : Set D)) (hw : IsIdempotent w)
    (i : Fin p.number) : IsSubuniverse w (p.partition.blocks i : Set D) := by
  intro a ha
  obtain ⟨c, hc⟩ := p.partition.nonempty i
  have haA r := p.partition.subset i (ha r)
  have hcA := p.partition.subset i hc
  have hrel (r : Fin m) : p.code (a r) c = true :=
    (p.same_class (a r) c (haA r) hcA).mp
      ((p.partition.classOf_eq (haA r) (ha r)).trans (p.partition.classOf_eq hcA hc).symm)
  have hwrel := p.maximal.1.2.2.2 a (fun _ => c) haA (fun _ => hcA) hrel
  rw [hw c] at hwrel
  have hlabel := (p.same_class (w a) c (hA a haA) hcA).mpr hwrel
  have hresult := p.partition.mem_classOf (w a) (hA a haA)
  rw [hlabel, p.partition.classOf_eq hcA hc] at hresult
  exact hresult

def maximalPartitionOfCode (domain : D ≃ Fin k) (w : (Fin m → D) → D) (A : Finset D)
    (r : Code D) (hr : MaximalProper w A r) : MaximalPartition w A where
  code := r
  maximal := hr
  number := (classBlocks domain A r).length
  partition := classPartition domain w A r hr.1
  two_le := classBlocks_two_le_of_proper domain w A r hr.1 hr.2.1
  number_le_card := classBlocks_length_le_card domain w A r hr.1
  same_class := classPartition_sameClass_iff domain w A r hr.1

def maximalRootPartitions (domain : D ≃ Fin k) (w : (Fin m → D) → D) (A : Finset D) :
    List (MaximalPartition w A) :=
  (maximalCodes domain w A).attach.map (fun r =>
    maximalPartitionOfCode domain w A r.val ((mem_maximalCodes_iff domain w A r.val).mp r.property))

theorem maximalRootPartitions_length_le (domain : D ≃ Fin k) (w : (Fin m → D) → D) (A : Finset D) :
    (maximalRootPartitions domain w A).length ≤ 2 ^ (k * k) := by
  simpa only [maximalRootPartitions, List.length_map, List.length_attach] using maximalCodes_length_le domain w A

theorem maximalRootPartitions_complete (domain : D ≃ Fin k) (w : (Fin m → D) → D)
    (A : Finset D) (hA : IsSubuniverse w (A : Set D))
    (c : OperationCongruence (restrictedOperation hA)) (hc : c.IsMaximalProper) :
    ∃ p ∈ maximalRootPartitions domain w A, p.congruence hA = c := by
  obtain ⟨r, hr, heq⟩ := exists_code w A hA c
  have hmax : MaximalProper w A r := (maximalProper_iff_congruence w A hA r hr).mpr (heq.symm ▸ hc)
  have hmem := (mem_maximalCodes_iff domain w A r).mpr hmax
  refine ⟨maximalPartitionOfCode domain w A r hmax, ?_, heq⟩
  exact List.mem_map.mpr ⟨⟨r, hmem⟩, List.mem_attach _ _, rfl⟩

/-- Every actual maximal congruence is represented with its exact related-pair
semantics by one of the computed labelled partitions. -/
theorem maximalRootPartitions_complete_relations (domain : D ≃ Fin k) (w : (Fin m → D) → D)
    (A : Finset D) (hA : IsSubuniverse w (A : Set D))
    (c : OperationCongruence (restrictedOperation hA)) (hc : c.IsMaximalProper) :
    ∃ p ∈ maximalRootPartitions domain w A, ∀ a b : A,
      c.setoid.r a b ↔ p.partition.classOf a.val a.property = p.partition.classOf b.val b.property := by
  obtain ⟨p, hp, heq⟩ := maximalRootPartitions_complete domain w A hA c hc
  refine ⟨p, hp, ?_⟩
  intro a b
  rw [← heq]
  exact p.related_iff_same_class hA a b

end ImpDichotomy.CSP.CongruenceCodes
