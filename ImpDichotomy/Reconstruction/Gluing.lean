import Mathlib.LinearAlgebra.Pi
import Mathlib.Tactic.Abel

/-!
# Pairwise gluing under a distributive kernel hypothesis

This file isolates the Chinese remainder argument in Lemma 3.4 of
*A Dichotomy Theorem for CSP-Based Ideal Membership*.

The distributive law for projection kernels is an explicit hypothesis. This
file does not assert that arbitrary subspaces satisfy that law, nor does it
establish the cyclic-operation hypotheses used to prove it in the paper.
-/

namespace ImpDichotomy.Reconstruction

section LinearMaps

variable {R V I : Type*} [Ring R] [AddCommGroup V] [Module R V]
variable {B : I → Type*} [∀ i, AddCommGroup (B i)] [∀ i, Module R (B i)]

/-- The common kernel of a finite family of linear maps. -/
def commonKernel (π : ∀ i, V →ₗ[R] B i) (s : Finset I) : Submodule R V where
  carrier := {v | ∀ i ∈ s, π i v = 0}
  zero_mem' := by simp
  add_mem' := by
    intro v w hv hw i hi
    simp only [map_add, hv i hi, hw i hi, add_zero]
  smul_mem' := by
    intro a v hv i hi
    simp only [map_smul, hv i hi, smul_zero]

@[simp]
theorem mem_commonKernel (π : ∀ i, V →ₗ[R] B i) (s : Finset I) (v : V) :
    v ∈ commonKernel π s ↔ ∀ i ∈ s, π i v = 0 := Iff.rfl

/-- The nontrivial inclusion of the finite distributive law used for gluing.

In mathematical notation, this says
`⋂ i ∈ s, (ker πᵢ + ker πⱼ) ⊆ (⋂ i ∈ s, ker πᵢ) + ker πⱼ`.
The converse inclusion holds for arbitrary submodules. Stating only this
direction keeps the hypothesis to exactly what the proof needs.
-/
def HasDistributiveKernels (π : ∀ i, V →ₗ[R] B i) : Prop :=
  ∀ (s : Finset I) (j : I) (v : V),
    (∀ i ∈ s, v ∈ LinearMap.ker (π i) ⊔ LinearMap.ker (π j)) →
      v ∈ commonKernel π s ⊔ LinearMap.ker (π j)

/-- Pairwise realizable values can be matched on any finite set of indices,
provided the kernels satisfy the stated finite distributive law.

Pairs with equal indices supply single-coordinate realizability.
-/
theorem exists_lift_finset_of_pairwise
    (π : ∀ i, V →ₗ[R] B i) (hdist : HasDistributiveKernels π)
    (z : ∀ i, B i)
    (hpair : ∀ i j, ∃ v : V, π i v = z i ∧ π j v = z j)
    (s : Finset I) :
    ∃ v : V, ∀ i ∈ s, π i v = z i := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨0, by simp⟩
  | @insert j s hj ih =>
    obtain ⟨h, hh⟩ := ih
    obtain ⟨g, hg, _⟩ := hpair j j
    have hdiff : h - g ∈ commonKernel π s ⊔ LinearMap.ker (π j) := by
      apply hdist s j (h - g)
      intro i hi
      obtain ⟨w, hwi, hwj⟩ := hpair i j
      have hleft : h - w ∈ LinearMap.ker (π i) := by
        change π i (h - w) = 0
        simp only [map_sub, hh i hi, hwi, sub_self]
      have hright : w - g ∈ LinearMap.ker (π j) := by
        change π j (w - g) = 0
        simp only [map_sub, hwj, hg, sub_self]
      exact Submodule.mem_sup.mpr ⟨h - w, hleft, w - g, hright, by abel⟩
    obtain ⟨a, ha, b, hb, hab⟩ := Submodule.mem_sup.mp hdiff
    have hrepr : h - a = g + b := by
      calc
        h - a = (h - g) + g - a := by abel
        _ = (a + b) + g - a := by rw [hab]
        _ = g + b := by abel
    refine ⟨h - a, ?_⟩
    intro i hi
    rcases Finset.mem_insert.mp hi with rfl | hi
    · rw [hrepr, map_add, hg]
      have hb' : π i b = 0 := hb
      simp only [hb', add_zero]
    · have ha' : π i a = 0 := ha i hi
      simp only [map_sub, hh i hi, ha', sub_zero]

/-- A finite family of linear maps admits a simultaneous lift whenever every
pair admits a lift and the kernels satisfy finite distributivity. -/
theorem exists_lift_of_pairwise [Fintype I]
    (π : ∀ i, V →ₗ[R] B i) (hdist : HasDistributiveKernels π)
    (z : ∀ i, B i)
    (hpair : ∀ i j, ∃ v : V, π i v = z i ∧ π j v = z j) :
    ∃ v : V, ∀ i, π i v = z i := by
  obtain ⟨v, hv⟩ := exists_lift_finset_of_pairwise π hdist z hpair Finset.univ
  exact ⟨v, fun i => hv i (Finset.mem_univ i)⟩

end LinearMaps

section Blocks

variable {R I : Type*} [Ring R]
variable {B : I → Type*} [∀ i, AddCommGroup (B i)] [∀ i, Module R (B i)]

/-- A coordinate projection restricted to a submodule of a product. -/
def blockProjection (H : Submodule R (∀ i, B i)) (i : I) : H →ₗ[R] B i where
  toFun := fun h => h.val i
  map_add' := by intros; rfl
  map_smul' := by intros; rfl

@[simp]
theorem blockProjection_apply
    (H : Submodule R (∀ i, B i)) (i : I) (h : H) :
    blockProjection H i h = h.val i := rfl

/-- The abstract block-gluing part of Lemma 3.4: if the restricted projection
kernels satisfy finite distributivity, membership is determined by all pairs
of blocks. The cyclic-operation argument establishing that hypothesis is a
separate theorem.
-/
theorem mem_iff_pairwise_blocks [Fintype I]
    (H : Submodule R (∀ i, B i))
    (hdist : HasDistributiveKernels (blockProjection H)) (z : ∀ i, B i) :
    z ∈ H ↔ ∀ i j, ∃ h ∈ H, h i = z i ∧ h j = z j := by
  constructor
  · intro hz i j
    exact ⟨z, hz, rfl, rfl⟩
  · intro hpair
    have hpair' : ∀ i j, ∃ h : H,
        blockProjection H i h = z i ∧ blockProjection H j h = z j := by
      intro i j
      obtain ⟨h, hh, hi, hj⟩ := hpair i j
      exact ⟨⟨h, hh⟩, hi, hj⟩
    obtain ⟨h, hh⟩ := exists_lift_of_pairwise (blockProjection H) hdist z hpair'
    have heq : h.val = z := funext hh
    exact heq ▸ h.property

end Blocks

end ImpDichotomy.Reconstruction
