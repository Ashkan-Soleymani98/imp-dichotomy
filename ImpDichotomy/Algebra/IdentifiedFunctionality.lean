import ImpDichotomy.Algebra.IdentifiedCardinality

/-!
# Functional deletion of a small identified slice

The smaller of the two possible equality-slice cardinalities makes every
remaining coordinate functional. This is the uniqueness step in Pinsker
math/0211420, Lemma 2.1.9.
-/

namespace ImpDichotomy.Algebra.OperationClone

variable {D : Type} [Fintype D] {n : ℕ}

theorem identified_eq_of_agree_off_of_small_card
    {R : Set (Fin (n + 2) → D)} (i j k : Fin (n + 2))
    (hij : i ≠ j) (hki : k ≠ i) (hkj : k ≠ j)
    (hproj : ((fun a : Fin (n + 2) → D => fun q => a (k.succAbove q)) '' R) =
      Set.univ)
    (hcard : (R ∩ coordinateHyperplane i j).ncard = Fintype.card D ^ n)
    {a b : Fin (n + 2) → D} (ha : a ∈ R) (hb : b ∈ R)
    (haij : a i = a j) (hbij : b i = b j)
    (hab : ∀ q, q ≠ k → a q = b q) : a = b := by
  classical
  obtain ⟨i₀, hi₀⟩ := Fin.exists_succAbove_eq hki.symm
  obtain ⟨j₀, hj₀⟩ := Fin.exists_succAbove_eq hkj.symm
  have hsurj := identified_projection_surjective i j k i₀ j₀ hi₀ hj₀ hproj
  have hij₀ : i₀ ≠ j₀ := by
    intro heq
    exact hij (hi₀.symm.trans ((congrArg k.succAbove heq).trans hj₀))
  letI : Fintype ↥(R ∩ coordinateHyperplane i j) := Fintype.ofFinite _
  letI : Fintype (coordinateHyperplane (D := D) i₀ j₀) := Fintype.ofFinite _
  have hcards : Fintype.card ↥(R ∩ coordinateHyperplane i j) =
      Fintype.card (coordinateHyperplane (D := D) i₀ j₀) := by
    have htarget := coordinateHyperplane_ncard (D := D) i₀ j₀ hij₀
    simpa only [← Nat.card_coe_set_eq, Nat.card_eq_fintype_card] using hcard.trans htarget.symm
  have hinj := ((Fintype.bijective_iff_surjective_and_card _).mpr ⟨hsurj, hcards⟩).1
  have heq := hinj (a₁ := (⟨a, ha, haij⟩ : ↥(R ∩ coordinateHyperplane i j)))
    (a₂ := (⟨b, hb, hbij⟩ : ↥(R ∩ coordinateHyperplane i j))) (by
      apply Subtype.ext
      funext q
      exact hab _ (Fin.succAbove_ne k q))
  exact congrArg Subtype.val heq

end ImpDichotomy.Algebra.OperationClone
