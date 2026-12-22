import ImpDichotomy.CSP.CoordinateForkQuotients

/-!
# Criticality descends to the actual coordinate-fork quotient

The quotient map reflects the original table exactly. Pulling back
compatible supersets therefore proves genuine meet irreducibility of the
quotient table. Essential tuples and the absence of dummy coordinates
also descend. No full-projection or affine-block theorem is assumed.
-/

namespace ImpDichotomy.CSP.Relations.CoordinateForkQuotients

open Algebra

variable {I : Type} {A : I → Type} {k : ℕ} [Fintype I] [DecidableEq I]
  (w : ∀ i,(Fin k → A i) → A i) {R : Set (∀ i,A i)}
  (hR : IsSubuniverse (productOperation w) R) (hsub : IsSubdirectRelation R)
  (hrect : IsRectangular R)

omit [Fintype I] in
theorem preimage_closed {S : Set (∀ i,Carrier w hR hsub hrect i)}
    (hS : IsSubuniverse (productOperation (operation w hR hsub hrect)) S) :
    IsSubuniverse (productOperation w) (mapTuple w hR hsub hrect ⁻¹' S) := by
  intro rows hrows
  change mapTuple w hR hsub hrect (productOperation w rows) ∈ S
  rw [mapTuple_product]
  exact hS _ hrows

theorem preimage_relation : mapTuple w hR hsub hrect ⁻¹' relation w hR hsub hrect=R := by
  ext a
  exact mem_relation_mapTuple_iff w hR hsub hrect a

theorem relation_meet_irreducible (hcritical : IsMeetIrreducible (productOperation w) R) :
    IsMeetIrreducible (productOperation (operation w hR hsub hrect))
      (relation w hR hsub hrect) := by
  refine ⟨relation_closed w hR hsub hrect,?_,?_⟩
  · intro hfull
    apply hcritical.proper
    rw [← preimage_relation w hR hsub hrect,hfull]
    rfl
  · intro S T hS hT hST
    have hpull : R=mapTuple w hR hsub hrect ⁻¹' S ∩ mapTuple w hR hsub hrect ⁻¹' T := by
      rw [← Set.preimage_inter,← hST,preimage_relation]
    rcases hcritical.irreducible _ _ (preimage_closed w hR hsub hrect hS)
      (preimage_closed w hR hsub hrect hT) hpull with heq | heq
    · left
      apply Set.Subset.antisymm (hST ▸ Set.inter_subset_left)
      intro q hq
      obtain ⟨a,rfl⟩ := mapTuple_surjective w hR hsub hrect q
      apply (mem_relation_mapTuple_iff w hR hsub hrect a).mpr
      exact heq.symm ▸ hq
    · right
      apply Set.Subset.antisymm (hST ▸ Set.inter_subset_right)
      intro q hq
      obtain ⟨a,rfl⟩ := mapTuple_surjective w hR hsub hrect q
      apply (mem_relation_mapTuple_iff w hR hsub hrect a).mpr
      exact heq.symm ▸ hq

theorem essentialTuple_mapTuple {a : ∀ i,A i} (ha : IsEssentialTuple R a) :
    IsEssentialTuple (relation w hR hsub hrect) (mapTuple w hR hsub hrect a) := by
  refine ⟨fun h => ha.1 ((mem_relation_mapTuple_iff w hR hsub hrect a).mp h),?_⟩
  intro i
  obtain ⟨b,hb⟩ := ha.2 i
  refine ⟨Quotient.mk (congruence w hR hsub hrect i).setoid b,?_⟩
  rw [← mapTuple_update]
  exact ⟨Function.update a i b,hb,rfl⟩

theorem relation_no_dummy (hno : NoDummy R) : NoDummy (relation w hR hsub hrect) := by
  intro i
  obtain ⟨a,ha,b,hb⟩ := hno i
  refine ⟨mapTuple w hR hsub hrect a,
    fun h => ha ((mem_relation_mapTuple_iff w hR hsub hrect a).mp h),
    Quotient.mk (congruence w hR hsub hrect i).setoid b,?_⟩
  rw [← mapTuple_update]
  exact ⟨Function.update a i b,hb,rfl⟩

theorem relation_critical (hcritical : IsCritical w R) :
    IsCritical (operation w hR hsub hrect) (relation w hR hsub hrect) :=
  ⟨relation_meet_irreducible w hR hsub hrect hcritical.meet_irreducible,
    relation_no_dummy w hR hsub hrect hcritical.no_dummy⟩

end ImpDichotomy.CSP.Relations.CoordinateForkQuotients
