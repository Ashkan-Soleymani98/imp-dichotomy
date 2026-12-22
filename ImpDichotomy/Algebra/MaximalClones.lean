import ImpDichotomy.Algebra.CloneLattice

/-!
# Maximal proper extensions of clones containing constants

Ternary selectors and constants interpolate any operation on a finite
universe. Thus the full clone is finitely generated over the constants,
and a chain of proper clones containing constants has a proper union.
Zorn gives a maximal proper clone above any proper such clone. The
classification of these maximal clones is a remaining theorem, not a
premise of these results.
-/

namespace ImpDichotomy.Algebra.OperationClone

variable {D : Type}

theorem point_update_mem [DecidableEq D] (C : OperationClone D) (hc : C.ContainsConstants)
    (hternary : ∀ g : (Fin 3 → D) → D, g ∈ C.operations 3)
    {n : ℕ} (f : (Fin n → D) → D) (hf : f ∈ C.operations n)
    (a : Fin n → D) (b : D) :
    (fun x => if x = a then b else f x) ∈ C.operations n := by
  classical
  have hbuild : ∀ T : Finset (Fin n),
      (fun x : Fin n → D => if ∀ i ∈ T, x i = a i then b else f x) ∈ C.operations n := by
    intro T
    induction T using Finset.induction_on with
    | empty => simpa only [Finset.notMem_empty, IsEmpty.forall_iff, implies_true, if_true] using hc n b
    | @insert i T hi ih =>
      let selector : (Fin 3 → D) → D := fun args =>
        if args 0 = a i then args 1 else args 2
      let inner : Fin 3 → (Fin n → D) → D :=
        ![fun x => x i, fun x => if ∀ j ∈ T, x j = a j then b else f x, f]
      have hinner : ∀ q, inner q ∈ C.operations n := by
        intro q
        fin_cases q
        · exact C.projections n i
        · exact ih
        · exact hf
      have hcomp := C.composition 3 n selector inner (hternary selector) hinner
      have heq : (fun x => selector (fun q => inner q x)) =
          fun x : Fin n → D => if ∀ j ∈ insert i T, x j = a j then b else f x := by
        funext x
        by_cases hxi : x i = a i <;>
          by_cases hT : ∀ j ∈ T, x j = a j <;>
          simp [selector, inner, hxi, hT]
      exact heq ▸ hcomp
  have h := hbuild Finset.univ
  have heq : (fun x : Fin n → D => if ∀ i ∈ Finset.univ, x i = a i then b else f x) =
      fun x : Fin n → D => if x = a then b else f x := by
    funext x
    have hiff : (∀ i ∈ (Finset.univ : Finset (Fin n)), x i = a i) ↔ x = a :=
      ⟨fun h => funext (fun i => h i (Finset.mem_univ i)), fun h i _ => congrFun h i⟩
    simp only [hiff]
  exact heq ▸ h

theorem eq_full_of_all_ternary [Fintype D] [Nonempty D]
    (C : OperationClone D) (hc : C.ContainsConstants)
    (hternary : ∀ g : (Fin 3 → D) → D, g ∈ C.operations 3) : C = ⊤ := by
  classical
  apply le_antisymm le_top
  intro n f hf
  have hinterpolate : ∀ S : Finset (Fin n → D),
      ∃ g ∈ C.operations n, ∀ a ∈ S, g a = f a := by
    intro S
    induction S using Finset.induction_on with
    | empty =>
      exact ⟨fun _ => Classical.arbitrary D, hc n _, by simp⟩
    | @insert a S ha ih =>
      obtain ⟨g, hg, hmatch⟩ := ih
      refine ⟨fun x => if x = a then f a else g x,
        C.point_update_mem hc hternary g hg a (f a), ?_⟩
      intro x hx
      rcases Finset.mem_insert.mp hx with hxa | hxS
      · subst x
        exact if_pos rfl
      · have hxa : x ≠ a := fun heq => ha (heq ▸ hxS)
        exact (if_neg hxa).trans (hmatch x hxS)
  obtain ⟨g, hg, hmatch⟩ := hinterpolate Finset.univ
  have heq : g = f := funext (fun a => hmatch a (Finset.mem_univ a))
  exact heq ▸ hg

/-- The upper union of proper constant-containing clones is proper on a
finite nonempty universe. Finite generation is proved above by selectors. -/
theorem chainUnion_ne_full [Fintype D] [Nonempty D]
    (S : Set (OperationClone D)) (hchain : IsChain (· ≤ ·) S) (hne : S.Nonempty)
    (hc : ∀ C ∈ S, C.ContainsConstants) (hproper : ∀ C ∈ S, C ≠ ⊤) :
    chainUnion S hchain hne ≠ ⊤ := by
  classical
  intro hfull
  have hmembers (f : (Fin 3 → D) → D) : ∃ C ∈ S, f ∈ C.operations 3 := by
    have hmem : f ∈ (chainUnion S hchain hne).operations 3 := hfull.symm ▸ Set.mem_univ f
    exact hmem
  choose C hC hfC using hmembers
  obtain ⟨H, hH, hle⟩ := finite_family_upper S hchain hne C hC
  have hternary (f : (Fin 3 → D) → D) : f ∈ H.operations 3 := hle f 3 (hfC f)
  exact hproper H hH (H.eq_full_of_all_ternary (hc H hH) hternary)

/-- Actual maximal proper extension, ready for the remaining Rosenberg
classification proof. There is no classification assumption. -/
theorem exists_maximal_proper_extension [Fintype D] [Nonempty D]
    (C : OperationClone D) (hc : C.ContainsConstants) (hproper : C ≠ ⊤) :
    ∃ H : OperationClone D, C ≤ H ∧ H ≠ ⊤ ∧
      ∀ K : OperationClone D, H ≤ K → K ≠ ⊤ → K = H := by
  let S : Set (OperationClone D) := {H | H ≠ ⊤ ∧ C ≤ H}
  have hchains : ∀ T ⊆ S, IsChain (· ≤ ·) T → T.Nonempty →
      ∃ H ∈ S, ∀ K ∈ T, K ≤ H := by
    intro T hTS hchain hne
    have hconstants (H : OperationClone D) (hH : H ∈ T) : H.ContainsConstants :=
      fun n d => (hTS hH).2 n (hc n d)
    refine ⟨chainUnion T hchain hne, ⟨?_, ?_⟩,
      fun K hK => le_chainUnion T hchain hne hK⟩
    · exact chainUnion_ne_full T hchain hne hconstants (fun H hH => (hTS hH).1)
    · obtain ⟨H, hH⟩ := hne
      exact (hTS hH).2.trans (le_chainUnion T hchain ⟨H, hH⟩ hH)
  obtain ⟨H, hCH, hH, hmax⟩ := zorn_le_nonempty₀ S
    (fun T hTS hchain K hK => hchains T hTS hchain ⟨K, hK⟩) C ⟨hproper, le_rfl⟩
  refine ⟨H, hCH, hH.1, ?_⟩
  intro K hHK hKproper
  exact (hmax ⟨hKproper, hCH.trans hHK⟩ hHK).antisymm hHK

end ImpDichotomy.Algebra.OperationClone
