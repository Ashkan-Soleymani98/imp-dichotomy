import ImpDichotomy.Algebra.FiniteClones
import Mathlib.Order.Zorn

/-!
# Intersections and chain unions of operation clones

Arbitrary intersections define the complete clone lattice. Nonempty chain
unions are computed operation by operation: a finite composition uses only
finitely many members of the chain, which have a common upper member. This
also gives maximal extensions avoiding a fixed operation. Such an extension
is not claimed to be a maximal proper clone; that further step requires a
finite generation argument for the full clone.
-/

namespace ImpDichotomy.Algebra.OperationClone

variable {D : Type}

def intersection (S : Set (OperationClone D)) : OperationClone D where
  operations := fun n f => ∀ C ∈ S, f ∈ C.operations n
  projections := fun n i C hC => C.projections n i
  composition := by
    intro m n f g hf hg C hC
    exact C.composition m n f g (hf C hC) (fun i => hg i C hC)

instance : InfSet (OperationClone D) := ⟨intersection⟩

theorem intersection_isGLB (S : Set (OperationClone D)) : IsGLB S (intersection S) := by
  constructor
  · intro C hC n f hf
    exact hf C hC
  · intro C hC n f hf H hH
    exact hC hH n hf

instance : CompleteLattice (OperationClone D) := {
  completeLatticeOfInf (OperationClone D) intersection_isGLB with
  top := full
  le_top := fun _ _ => Set.subset_univ _
}

theorem finite_family_upper [Fintype I]
    (S : Set (OperationClone D)) (hchain : IsChain (· ≤ ·) S) (hne : S.Nonempty)
    (C : I → OperationClone D) (hC : ∀ i, C i ∈ S) :
    ∃ H ∈ S, ∀ i, C i ≤ H := by
  classical
  have hfinite : ∀ T : Finset I, ∃ H ∈ S, ∀ i ∈ T, C i ≤ H := by
    intro T
    induction T using Finset.induction_on with
    | empty =>
      obtain ⟨H, hH⟩ := hne
      exact ⟨H, hH, by simp⟩
    | @insert i T hi ih =>
      obtain ⟨H, hH, hle⟩ := ih
      obtain ⟨K, hK, hiK, hHK⟩ := hchain.directedOn (C i) (hC i) H hH
      refine ⟨K, hK, ?_⟩
      intro j hj
      rcases Finset.mem_insert.mp hj with hji | hj
      · exact hji ▸ hiK
      · exact (hle j hj).trans hHK
  obtain ⟨H, hH, hle⟩ := hfinite Finset.univ
  exact ⟨H, hH, fun i => hle i (Finset.mem_univ i)⟩

def chainUnion (S : Set (OperationClone D)) (hchain : IsChain (· ≤ ·) S)
    (hne : S.Nonempty) : OperationClone D where
  operations := fun n f => ∃ C ∈ S, f ∈ C.operations n
  projections := by
    intro n i
    obtain ⟨C, hC⟩ := hne
    exact ⟨C, hC, C.projections n i⟩
  composition := by
    classical
    intro m n f g hf hg
    obtain ⟨C, hC, hfC⟩ := hf
    choose H hH hgH using hg
    let family : Option (Fin m) → OperationClone D :=
      fun i => match i with | none => C | some j => H j
    have hfamily (i : Option (Fin m)) : family i ∈ S := by
      cases i with
      | none => exact hC
      | some j => exact hH j
    obtain ⟨K, hK, hle⟩ := finite_family_upper S hchain hne family hfamily
    exact ⟨K, hK, K.composition m n f g (hle none m hfC)
      (fun i => hle (some i) n (hgH i))⟩

@[simp] theorem mem_chainUnion (S : Set (OperationClone D)) (hchain : IsChain (· ≤ ·) S)
    (hne : S.Nonempty) (n : ℕ) (f : (Fin n → D) → D) :
    f ∈ (chainUnion S hchain hne).operations n ↔ ∃ C ∈ S, f ∈ C.operations n := Iff.rfl

theorem le_chainUnion (S : Set (OperationClone D)) (hchain : IsChain (· ≤ ·) S)
    (hne : S.Nonempty) {C : OperationClone D} (hC : C ∈ S) : C ≤ chainUnion S hchain hne :=
  fun _ _ hf => ⟨C, hC, hf⟩

theorem chainUnion_le (S : Set (OperationClone D)) (hchain : IsChain (· ≤ ·) S)
    (hne : S.Nonempty) {C : OperationClone D} (hC : ∀ H ∈ S, H ≤ C) :
    chainUnion S hchain hne ≤ C := by
  intro n f hf
  obtain ⟨H, hH, hfH⟩ := hf
  exact hC H hH n hfH

theorem chainUnion_eq_sSup (S : Set (OperationClone D)) (hchain : IsChain (· ≤ ·) S)
    (hne : S.Nonempty) : chainUnion S hchain hne = sSup S := by
  apply le_antisymm
  · exact chainUnion_le S hchain hne (fun H hH => le_sSup hH)
  · exact sSup_le (fun H hH => le_chainUnion S hchain hne hH)

/-- Zorn's lemma extends a clone while continuing to omit a specified
operation. Maximality here is explicitly within that omission condition. -/
theorem exists_maximal_avoiding (C : OperationClone D) {n : ℕ}
    (f : (Fin n → D) → D) (hf : f ∉ C.operations n) :
    ∃ H : OperationClone D, C ≤ H ∧ f ∉ H.operations n ∧
      ∀ K : OperationClone D, H ≤ K → f ∉ K.operations n → K = H := by
  let S : Set (OperationClone D) := {H | f ∉ H.operations n}
  have hchains : ∀ T ⊆ S, IsChain (· ≤ ·) T → T.Nonempty →
      ∃ H ∈ S, ∀ K ∈ T, K ≤ H := by
    intro T hTS hchain hne
    refine ⟨chainUnion T hchain hne, ?_, fun K hK => le_chainUnion T hchain hne hK⟩
    intro hmem
    obtain ⟨K, hK, hfK⟩ := hmem
    exact hTS hK hfK
  obtain ⟨H, hCH, hH, hmax⟩ := zorn_le_nonempty₀ S
    (fun T hTS hchain K hK => hchains T hTS hchain ⟨K, hK⟩) C hf
  refine ⟨H, hCH, hH, ?_⟩
  intro K hHK hfK
  exact (hmax hfK hHK).antisymm hHK

end ImpDichotomy.Algebra.OperationClone
