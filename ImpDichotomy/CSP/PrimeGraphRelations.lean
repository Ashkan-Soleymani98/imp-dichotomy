import ImpDichotomy.CSP.SumClosedCosets
import Mathlib.GroupTheory.SpecificGroups.Cyclic

/-!
# A sum-compatible relation with one prime coordinate is an affine graph

For an additive subgroup of `V × K` projecting onto `V`, the vertical
subgroup is zero or full when `K` is a simple additive group.  A missing
point rules out the full case.  Unique fibers construct an actual additive
homomorphism.  Translating a finite sum-compatible relation gives its
affine version, the key final step of Zhuk Theorem 5.7.
-/

namespace ImpDichotomy.CSP.PrimeAffine

open Algebra

variable {V K : Type} [AddCommGroup V] [AddCommGroup K]

def FullFirstProjection (R : Set (V × K)) : Prop := ∀ x : V, ∃ z : K, (x, z) ∈ R

def verticalSubgroup (H : AddSubgroup (V × K)) : AddSubgroup K where
  carrier := {z | (0, z) ∈ H}
  zero_mem' := H.zero_mem
  add_mem' := by
    intro a b ha hb
    simpa only [Prod.mk_add_mk, zero_add] using H.add_mem ha hb
  neg_mem' := by
    intro a ha
    simpa only [Prod.neg_mk, neg_zero] using H.neg_mem ha

theorem subgroup_eq_top_of_vertical_top (H : AddSubgroup (V × K))
    (hproj : FullFirstProjection (H : Set (V × K))) (hvert : verticalSubgroup H = ⊤) : H = ⊤ := by
  apply top_unique
  rintro ⟨x, z⟩ _
  obtain ⟨y, hy⟩ := hproj x
  have hv : z - y ∈ verticalSubgroup H := hvert.symm ▸ AddSubgroup.mem_top (z - y)
  have hsum := H.add_mem hy hv
  have heq : (x, y) + (0, z - y) = (x, z) := by
    ext <;> simp only [Prod.fst_add, Prod.snd_add, add_zero]
    abel
  exact heq ▸ hsum

theorem vertical_eq_bot_of_ne_top [IsSimpleAddGroup K] (H : AddSubgroup (V × K))
    (hproj : FullFirstProjection (H : Set (V × K))) (hne : H ≠ ⊤) : verticalSubgroup H = ⊥ := by
  exact (eq_bot_or_eq_top (verticalSubgroup H)).resolve_right
    (fun h => hne (subgroup_eq_top_of_vertical_top H hproj h))

theorem subgroup_second_unique [IsSimpleAddGroup K] (H : AddSubgroup (V × K))
    (hproj : FullFirstProjection (H : Set (V × K))) (hne : H ≠ ⊤)
    {x : V} {a b : K} (ha : (x, a) ∈ H) (hb : (x, b) ∈ H) : a = b := by
  have hsub : a - b ∈ verticalSubgroup H := by
    simpa only [Prod.mk_sub_mk, sub_self] using H.sub_mem ha hb
  rw [vertical_eq_bot_of_ne_top H hproj hne] at hsub
  exact sub_eq_zero.mp hsub

noncomputable def graphHom [IsSimpleAddGroup K] (H : AddSubgroup (V × K))
    (hproj : FullFirstProjection (H : Set (V × K))) (hne : H ≠ ⊤) : V →+ K where
  toFun := fun x => Classical.choose (hproj x)
  map_zero' := subgroup_second_unique H hproj hne (Classical.choose_spec (hproj 0)) H.zero_mem
  map_add' := by
    intro x y
    exact subgroup_second_unique H hproj hne (Classical.choose_spec (hproj (x + y)))
      (H.add_mem (Classical.choose_spec (hproj x)) (Classical.choose_spec (hproj y)))

theorem graphHom_spec [IsSimpleAddGroup K] (H : AddSubgroup (V × K))
    (hproj : FullFirstProjection (H : Set (V × K))) (hne : H ≠ ⊤) (x : V) :
    (x, graphHom H hproj hne x) ∈ H := Classical.choose_spec (hproj x)

theorem mem_subgroup_graphHom_iff [IsSimpleAddGroup K] (H : AddSubgroup (V × K))
    (hproj : FullFirstProjection (H : Set (V × K))) (hne : H ≠ ⊤) (x : V) (z : K) :
    (x, z) ∈ H ↔ graphHom H hproj hne x = z := by
  constructor
  · intro hx
    exact subgroup_second_unique H hproj hne (graphHom_spec H hproj hne x) hx
  · intro heq
    exact heq ▸ graphHom_spec H hproj hne x

theorem exists_affine_graph_of_sumClosed [Finite V] [Finite K] [IsSimpleAddGroup K]
    {k : ℕ} (hk : 2 ≤ k)
    (hid : IsIdempotent (sumOperation (G := V × K) (k := k)))
    {R : Set (V × K)} (hR : IsSubuniverse (sumOperation (G := V × K) (k := k)) R)
    (hproj : FullFirstProjection R) (hproper : R ≠ Set.univ) :
    ∃ f : V →+ K, ∃ b : K, ∀ x : V, ∀ z : K, (x, z) ∈ R ↔ z = f x + b := by
  obtain ⟨b, hb⟩ := hproj 0
  let H := translatedSubgroup hk hid hR (0, b) hb
  have hHproj : FullFirstProjection (H : Set (V × K)) := by
    intro x
    obtain ⟨z, hz⟩ := hproj x
    refine ⟨z - b, ?_⟩
    change (x, z - b) + (0, b) ∈ R
    simpa only [Prod.mk_add_mk, add_zero, sub_add_cancel] using hz
  have hHne : H ≠ ⊤ := by
    intro heq
    apply hproper
    apply Set.eq_univ_of_forall
    intro v
    apply (mem_iff_sub_mem_translatedSubgroup hk hid hR (0, b) hb v).mpr
    rw [show translatedSubgroup hk hid hR (0, b) hb = ⊤ from heq]
    exact AddSubgroup.mem_top _
  refine ⟨graphHom H hHproj hHne, b, ?_⟩
  intro x z
  rw [mem_iff_sub_mem_translatedSubgroup hk hid hR (0, b) hb (x, z)]
  simp only [Prod.mk_sub_mk, sub_zero]
  change (x, z - b) ∈ H ↔ z = graphHom H hHproj hHne x + b
  rw [mem_subgroup_graphHom_iff]
  constructor
  · intro heq
    exact sub_eq_iff_eq_add.mp heq.symm
  · intro heq
    rw [heq, add_sub_cancel_right]

end ImpDichotomy.CSP.PrimeAffine
