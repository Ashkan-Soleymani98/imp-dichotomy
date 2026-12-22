import ImpDichotomy.Reconstruction.Gluing
import Mathlib.LinearAlgebra.Multilinear.Basic
import Mathlib

/-!
# Absorbing subspaces and distributivity

This is Lemma 3.3 of the paper, separated from the integer-congruence argument.
Diagonal spanning of closed subspaces is stated explicitly here and is the
consequence to be supplied by the cyclic operation. It is not asserted for
arbitrary multilinear maps.
-/

namespace ImpDichotomy.Reconstruction

variable {I V : Type} [AddCommGroup V] [Module ℚ V]

def ClosedUnder (T : MultilinearMap ℚ (fun _ : I => V) V) (H : Submodule ℚ V) : Prop :=
  ∀ v : I → V, (∀ i, v i ∈ H) → T v ∈ H

def Absorbing (T : MultilinearMap ℚ (fun _ : I => V) V)
    (H J : Submodule ℚ V) : Prop :=
  J ≤ H ∧ ∀ (v : I → V), (∀ i, v i ∈ H) → ∀ i, v i ∈ J → T v ∈ J

def DiagonallySpanning (T : MultilinearMap ℚ (fun _ : I => V) V) : Prop :=
  ∀ H : Submodule ℚ V, ClosedUnder T H →
    Submodule.span ℚ (Set.range (fun u : H => T (fun _ => u.val))) = H

/-- Restrict a closed multilinear operation to a subspace in every argument. -/
noncomputable def restrictOperation (T : MultilinearMap ℚ (fun _ : I => V) V)
    (H : Submodule ℚ V) (hH : ClosedUnder T H) :
    MultilinearMap ℚ (fun _ : I => H) H :=
  (T.compLinearMap (fun _ => H.subtype)).codRestrict H
    (fun v => hH _ (fun i => (v i).property))

/-- Diagonal spanning passes to a closed subspace. -/
theorem diagonallySpanning_restrict
    (T : MultilinearMap ℚ (fun _ : I => V) V) (hspan : DiagonallySpanning T)
    (H : Submodule ℚ V) (hH : ClosedUnder T H) :
    DiagonallySpanning (restrictOperation T H hH) := by
  classical
  let Tr := restrictOperation T H hH
  intro U hU
  let W := U.map H.subtype
  have hW : ClosedUnder T W := by
    intro v hv
    have hex : ∀ i, ∃ u : H, u ∈ U ∧ H.subtype u = v i := by
      intro i
      exact Submodule.mem_map.mp (hv i)
    choose u hu heq using hex
    refine Submodule.mem_map.mpr ⟨Tr u, hU u hu, ?_⟩
    change T (fun i => (u i).val) = T v
    exact congrArg T (funext heq)
  have hset : H.subtype '' Set.range (fun u : U => Tr (fun _ => u.val)) =
      Set.range (fun w : W => T (fun _ => w.val)) := by
    ext v
    constructor
    · rintro ⟨y, ⟨u, rfl⟩, rfl⟩
      refine ⟨⟨u.val.val, Submodule.mem_map.mpr ⟨u.val, u.property, rfl⟩⟩, rfl⟩
    · rintro ⟨w, rfl⟩
      obtain ⟨u, hu, heq⟩ := Submodule.mem_map.mp w.property
      refine ⟨Tr (fun _ => u), ⟨⟨u, hu⟩, rfl⟩, ?_⟩
      change T (fun _ => u.val) = T (fun _ => w.val)
      rw [show u.val = w.val from heq]
  apply Submodule.map_injective_of_injective H.injective_subtype
  rw [Submodule.map_span, hset, hspan W hW]

theorem absorbing_inf {T : MultilinearMap ℚ (fun _ : I => V) V}
    {H J K : Submodule ℚ V} (hJ : Absorbing T H J) (hK : Absorbing T H K) :
    Absorbing T H (J ⊓ K) := by
  refine ⟨inf_le_left.trans hJ.1, ?_⟩
  intro v hv i hi
  exact ⟨hJ.2 v hv i hi.1, hK.2 v hv i hi.2⟩

theorem absorbing_sup {T : MultilinearMap ℚ (fun _ : I => V) V}
    {H J K : Submodule ℚ V} (hJ : Absorbing T H J) (hK : Absorbing T H K) :
    Absorbing T H (J ⊔ K) := by
  classical
  refine ⟨sup_le hJ.1 hK.1, ?_⟩
  intro v hv i hi
  obtain ⟨a, ha, b, hb, hab⟩ := Submodule.mem_sup.mp hi
  have hu : Function.update v i (a + b) = v := by
    rw [hab, Function.update_eq_self]
  rw [← hu, T.map_update_add]
  apply Submodule.add_mem
  · apply (show J ≤ J ⊔ K from le_sup_left)
    apply hJ.2 (Function.update v i a) ?_ i (by simpa using ha)
    intro j
    by_cases hji : j = i
    · subst j; simpa using hJ.1 ha
    · simpa [Function.update_of_ne hji] using hv j
  · apply (show K ≤ J ⊔ K from le_sup_right)
    apply hK.2 (Function.update v i b) ?_ i (by simpa using hb)
    intro j
    by_cases hji : j = i
    · subst j; simpa using hK.1 hb
    · simpa [Function.update_of_ne hji] using hv j

theorem absorbing_closed [Nonempty I]
    {T : MultilinearMap ℚ (fun _ : I => V) V}
    {H J : Submodule ℚ V} (hJ : Absorbing T H J) : ClosedUnder T J := by
  intro v hv
  let i : I := Classical.arbitrary I
  exact hJ.2 v (fun j => hJ.1 (hv j)) i (hv i)

/-- The first distributive identity in Lemma 3.3. Two distinct slots are
essential: the first supplies absorption in `J`, and the second is split. -/
theorem absorbing_inf_sup_distrib
    (T : MultilinearMap ℚ (fun _ : I => V) V) (hspan : DiagonallySpanning T)
    (i j : I) (hij : i ≠ j)
    {H J K L : Submodule ℚ V}
    (hJ : Absorbing T H J) (hK : Absorbing T H K) (hL : Absorbing T H L) :
    J ⊓ (K ⊔ L) = (J ⊓ K) ⊔ (J ⊓ L) := by
  classical
  letI : Nonempty I := ⟨i⟩
  apply le_antisymm
  · have hU := absorbing_inf hJ (absorbing_sup hK hL)
    rw [← hspan (J ⊓ (K ⊔ L)) (absorbing_closed hU)]
    apply Submodule.span_le.mpr
    rintro _ ⟨u, rfl⟩
    change T (fun _ => u.val) ∈ (J ⊓ K) ⊔ (J ⊓ L)
    obtain ⟨a, ha, b, hb, hab⟩ := Submodule.mem_sup.mp u.property.2
    have heq : Function.update (fun _ : I => u.val) j (a + b) =
        (fun _ : I => u.val) := by
      rw [hab, Function.update_eq_self]
    rw [← heq, T.map_update_add]
    apply Submodule.add_mem
    · apply (show J ⊓ K ≤ (J ⊓ K) ⊔ (J ⊓ L) from le_sup_left)
      have hH : ∀ q, Function.update (fun _ : I => u.val) j a q ∈ H := by
        intro q
        by_cases hq : q = j
        · subst q; simpa using hK.1 ha
        · simpa [Function.update_of_ne hq] using hJ.1 u.property.1
      exact ⟨hJ.2 _ hH i (by simpa [Function.update_of_ne hij] using u.property.1),
        hK.2 _ hH j (by simpa using ha)⟩
    · apply (show J ⊓ L ≤ (J ⊓ K) ⊔ (J ⊓ L) from le_sup_right)
      have hH : ∀ q, Function.update (fun _ : I => u.val) j b q ∈ H := by
        intro q
        by_cases hq : q = j
        · subst q; simpa using hL.1 hb
        · simpa [Function.update_of_ne hq] using hJ.1 u.property.1
      exact ⟨hJ.2 _ hH i (by simpa [Function.update_of_ne hij] using u.property.1),
        hL.2 _ hH j (by simpa using hb)⟩
  · exact sup_le (inf_le_inf_left J le_sup_left) (inf_le_inf_left J le_sup_right)

/-- The second distributive identity in Lemma 3.3. -/
theorem absorbing_sup_inf_distrib
    (T : MultilinearMap ℚ (fun _ : I => V) V) (hspan : DiagonallySpanning T)
    (i j : I) (hij : i ≠ j)
    {H J K L : Submodule ℚ V}
    (hJ : Absorbing T H J) (hK : Absorbing T H K) (hL : Absorbing T H L) :
    (J ⊔ L) ⊓ (K ⊔ L) = (J ⊓ K) ⊔ L := by
  rw [absorbing_inf_sup_distrib T hspan i j hij (absorbing_sup hJ hL) hK hL]
  have hLsub : (J ⊔ L) ⊓ L = L := inf_eq_right.mpr
    (show L ≤ J ⊔ L from le_sup_right)
  rw [hLsub, inf_comm (J ⊔ L) K]
  rw [absorbing_inf_sup_distrib T hspan i j hij hK hJ hL]
  have hKL : (K ⊓ L) ⊔ L = L := sup_eq_right.mpr inf_le_right
  rw [inf_comm K J, sup_assoc, hKL]

theorem absorbing_top (T : MultilinearMap ℚ (fun _ : I => V) V) :
    Absorbing T ⊤ ⊤ := by
  exact ⟨le_rfl, fun _ _ _ _ => Submodule.mem_top⟩

section Kernels

variable {Jx : Type} {B : Jx → Type}
  [∀ j, AddCommGroup (B j)] [∀ j, Module ℚ (B j)]

@[simp]
theorem commonKernel_empty (π : ∀ j, V →ₗ[ℚ] B j) : commonKernel π ∅ = ⊤ := by
  ext v
  simp

@[simp]
theorem commonKernel_insert [DecidableEq Jx] (π : ∀ j, V →ₗ[ℚ] B j)
    (j : Jx) (s : Finset Jx) :
    commonKernel π (insert j s) = LinearMap.ker (π j) ⊓ commonKernel π s := by
  ext v
  simp [LinearMap.mem_ker]

theorem absorbing_commonKernel
    (T : MultilinearMap ℚ (fun _ : I => V) V) (π : ∀ j, V →ₗ[ℚ] B j)
    (hker : ∀ j, Absorbing T ⊤ (LinearMap.ker (π j))) (s : Finset Jx) :
    Absorbing T ⊤ (commonKernel π s) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using absorbing_top T
  | insert j s hj ih =>
    rw [commonKernel_insert]
    exact absorbing_inf (hker j) ih

/-- Distributivity of absorbing kernels supplies the finite gluing hypothesis. -/
theorem distributiveKernels_of_absorbing
    (T : MultilinearMap ℚ (fun _ : I => V) V) (hspan : DiagonallySpanning T)
    (i j : I) (hij : i ≠ j) (π : ∀ a, V →ₗ[ℚ] B a)
    (hker : ∀ a, Absorbing T ⊤ (LinearMap.ker (π a))) :
    HasDistributiveKernels π := by
  classical
  intro s a v hv
  induction s using Finset.induction_on with
  | empty => simp
  | insert b s hb ih =>
    rw [commonKernel_insert]
    rw [← absorbing_sup_inf_distrib T hspan i j hij
      (hker b) (absorbing_commonKernel T π hker s) (hker a)]
    exact ⟨hv b (Finset.mem_insert_self b s),
      ih (fun q hq => hv q (Finset.mem_insert_of_mem hq))⟩

end Kernels

end ImpDichotomy.Reconstruction
