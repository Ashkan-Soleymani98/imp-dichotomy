import ImpDichotomy.Algebra.CyclicProductInduction

/-!
# Base and terminal cases of the cyclic-relation induction
-/

namespace ImpDichotomy.CyclicBaseCases

open Algebra CyclicCriterion CyclicLifting CyclicProjections CyclicProperFork

variable {D : Type} {k p : ℕ}

def diagonalHom (t : (Fin k → D) → D) (n : ℕ) :
    OperationHom t (powerOperation (X := Fin n) t) :=
  ⟨fun b _ => b, fun _ => rfl⟩

theorem diagonalHom_image_one (t : (Fin k → D) → D) (I : Set D) :
    diagonalHom t 1 '' I = powerSubset I (Fin 1) := by
  apply Set.Subset.antisymm
  · rintro a ⟨b, hb, rfl⟩ i
    exact hb
  · intro a ha
    refine ⟨a 0, ha 0, ?_⟩
    funext i
    rw [Fin.eq_zero i]
    rfl

theorem diagonalHom_image_univ_one (t : (Fin k → D) → D) :
    diagonalHom t 1 '' Set.univ = Set.univ := by
  rw [diagonalHom_image_one]
  ext a
  exact ⟨fun _ => Set.mem_univ _, fun _ _ => Set.mem_univ _⟩

theorem prefixSet_one_eq_univ {R : Set (ZMod p → D)}
    (hfull : coordinateProjection R 0 = Set.univ) : prefixSet R 1 = Set.univ := by
  apply Set.Subset.antisymm (Set.subset_univ _)
  intro a ha
  have ha0 : a 0 ∈ coordinateProjection R 0 := hfull.symm ▸ Set.mem_univ _
  obtain ⟨v, hv, hv0⟩ := ha0
  refine ⟨v, hv, ?_⟩
  funext i
  rw [Fin.eq_zero i]
  simpa only [prefixTuple, Fin.val_zero, Nat.cast_zero] using hv0

theorem minimalProductProperty_one [Fintype D] (t : (Fin k → D) → D)
    {R : Set (ZMod p → D)} (hfull : coordinateProjection R 0 = Set.univ) :
    MinimalProductProperty t R 1 := by
  intro sets hsets hinter
  have himage := (diagonalHom t 1).minimalAbsorbing_image (hsets 0)
  rw [diagonalHom_image_univ_one, diagonalHom_image_one] at himage
  have hproduct : productSubset sets = powerSubset (sets 0) (Fin 1) := by
    ext a
    constructor
    · intro ha i
      have h := ha i
      simpa only [Fin.eq_zero i] using h
    · intro ha i
      simpa only [Fin.eq_zero i] using ha i
  rw [prefixSet_one_eq_univ hfull, hproduct]
  exact himage

theorem exists_minimal_power_one [Fintype D] (t : (Fin k → D) → D)
    {R : Set (ZMod p → D)} (hne : R.Nonempty)
    (hfull : coordinateProjection R 0 = Set.univ) :
    ∃ I : Set D, IsMinimalAbsorbing t Set.univ I ∧
      IsMinimalAbsorbing (powerOperation t) (prefixSet R 1) (powerSubset I (Fin 1)) := by
  obtain ⟨a, ha⟩ := hne
  obtain ⟨I, hI⟩ := exists_minimalAbsorbing (t := t) (A := Set.univ)
    ⟨a 0, Set.mem_univ _⟩ (isSubuniverse_univ t)
  refine ⟨I, hI, ?_⟩
  have h := (diagonalHom t 1).minimalAbsorbing_image hI
  rwa [diagonalHom_image_univ_one, diagonalHom_image_one, ← prefixSet_one_eq_univ hfull] at h

theorem constant_of_constant_prefix_full_length [NeZero p]
    {R : Set (ZMod p → D)} (b : D) (hb : (fun _ : Fin p => b) ∈ prefixSet R p) :
    (fun _ : ZMod p => b) ∈ R := by
  obtain ⟨a, ha, hab⟩ := hb
  have heq : a = fun _ => b := by
    funext i
    simpa only [prefixTuple, ZMod.natCast_zmod_val] using
      congrFun hab ⟨i.val, ZMod.val_lt i⟩
  exact heq ▸ ha

theorem constant_of_nonempty_power_subset_full_prefix [NeZero p]
    {R : Set (ZMod p → D)} {I : Set D} (hIne : I.Nonempty)
    (hin : powerSubset I (Fin p) ⊆ prefixSet R p) :
    ∃ b : D, (fun _ : ZMod p => b) ∈ R := by
  obtain ⟨b, hb⟩ := hIne
  exact ⟨b, constant_of_constant_prefix_full_length b (hin (fun _ => hb))⟩

end ImpDichotomy.CyclicBaseCases
