import ImpDichotomy.Algebra.AbsorptionImages
import ImpDichotomy.Algebra.CyclicProjections
import ImpDichotomy.Algebra.CyclicReductions

/-!
# A distinct absorbing follower

Barto--Kozik Claim 4.9. A longest initial run in a minimal absorber has an
absorbing next-coordinate image disjoint from it. A minimal absorber in that
image gives the required distinct follower.
-/

namespace ImpDichotomy.CyclicFollowers

open Algebra CyclicCriterion CyclicLifting CyclicProjections

variable {D : Type} {k p : ℕ}

def PrefixIn (I : Set D) (n : ℕ) (a : ZMod p → D) : Prop :=
  ∀ i : Fin n, a (i.val : ZMod p) ∈ I

def prefixConstraint (I : Set D) (n : ℕ) : Set (ZMod p → D) := {a | PrefixIn I n a}

theorem prefixConstraint_absorbs {t : (Fin k → D) → D} {I : Set D}
    (hI : Absorbs t Set.univ I) (n : ℕ) :
    Absorbs (powerOperation t) Set.univ (prefixConstraint (p := p) I n) := by
  obtain ⟨m, hm, term, hterm⟩ := hI.witness
  refine ⟨Set.subset_univ _, isSubuniverse_univ _, ?_, m, hm, term, ?_⟩
  · intro a ha i
    exact hI.closed (fun j => a j (i.val : ZMod p)) (fun j => ha j i)
  · intro a ha j hj i
    rw [eval_powerOperation]
    exact hterm (fun q => a q (i.val : ZMod p)) (fun _ => Set.mem_univ _) j
      (fun q hq => hj q hq i)

/-- Claim 4.9's longest-run argument. Its no-all-`I`-tuple hypothesis is
supplied by the smaller-algebra induction hypothesis when `I` is proper. -/
theorem exists_distinct_minimal_follower [Fintype D] [NeZero p]
    {t : (Fin k → D) → D} {R : Set (ZMod p → D)}
    (hshift : TranslationInvariant R) (hclosed : ClosedUnder t R)
    (hfull : ∀ i : ZMod p, coordinateProjection R i = Set.univ)
    {I : Set D} (hI : IsMinimalAbsorbing t Set.univ I)
    (n : ℕ) (_hn : 0 < n) (hnp : n < p)
    (hprefix : ∃ a ∈ R, PrefixIn I n a)
    (hnoall : ¬ ∃ a ∈ R, ∀ i : ZMod p, a i ∈ I) :
    ∃ J : Set D, IsMinimalAbsorbing t Set.univ J ∧ J ≠ I ∧
      ∃ a ∈ R, PrefixIn I n a ∧ a (n : ZMod p) ∈ J := by
  classical
  let P (q : ℕ) : Prop := ∃ a ∈ R, PrefixIn I q a
  have hnotPp : ¬ P p := by
    rintro ⟨a, ha, haI⟩
    apply hnoall
    refine ⟨a, ha, ?_⟩
    intro i
    simpa only [ZMod.natCast_zmod_val] using haI ⟨i.val, ZMod.val_lt i⟩
  let q := Nat.findGreatest P p
  have hnq : n ≤ q := Nat.le_findGreatest (Nat.le_of_lt hnp) hprefix
  have hqP : P q := Nat.findGreatest_spec (Nat.le_of_lt hnp) hprefix
  have hqle : q ≤ p := Nat.findGreatest_le p
  have hqlt : q < p := by
    by_contra h
    have heq : q = p := by omega
    exact hnotPp (heq ▸ hqP)
  have hnotPsucc : ¬ P (q + 1) := by
    intro h
    have hle := Nat.le_findGreatest (by omega : q + 1 ≤ p) h
    change q + 1 ≤ q at hle
    omega
  let T : Set (ZMod p → D) := prefixConstraint I q ∩ R
  let f := coordinateHom t (q : ZMod p)
  let X : Set D := f '' T
  have hTabs : Absorbs (powerOperation t) R T :=
    (prefixConstraint_absorbs hI.absorbs q).restrict_ambient (Set.subset_univ _) hclosed
  have hRimage : f '' R = Set.univ := hfull (q : ZMod p)
  have hXabs : Absorbs t Set.univ X := by
    have h := f.absorbs_image hTabs
    rwa [hRimage] at h
  have hXne : X.Nonempty := by
    obtain ⟨a, ha, haI⟩ := hqP
    exact ⟨a (q : ZMod p), a, ⟨haI, ha⟩, rfl⟩
  have hdisjoint : Disjoint X I := by
    apply Set.disjoint_left.mpr
    intro b hbX hbI
    obtain ⟨a, ⟨haI, ha⟩, hab⟩ := hbX
    change a (q : ZMod p) = b at hab
    apply hnotPsucc
    refine ⟨a, ha, ?_⟩
    intro i
    by_cases hi : i.val < q
    · exact haI ⟨i.val, hi⟩
    · have heq : i.val = q := by omega
      change a (i.val : ZMod p) ∈ I
      rw [heq]
      exact hab.symm ▸ hbI
  obtain ⟨J, hJX, hJ⟩ := exists_minimalAbsorbing_subset hXne hXabs
  have hJI : J ≠ I := by
    intro heq
    obtain ⟨b, hb⟩ := hJ.nonempty
    exact Set.disjoint_left.mp hdisjoint (hJX hb) (heq ▸ hb)
  refine ⟨J, hJ, hJI, ?_⟩
  obtain ⟨b, hb⟩ := hJ.nonempty
  obtain ⟨a, ⟨haI, ha⟩, hab⟩ := hJX hb
  change a (q : ZMod p) = b at hab
  refine ⟨rotate ((q - n : ℕ) : ZMod p) a, hshift a ha _, ?_, ?_⟩
  · intro i
    have hi : i.val + (q - n) < q := by omega
    have h := haI ⟨i.val + (q - n), hi⟩
    simpa only [rotate, Nat.cast_add] using h
  · change a ((n : ZMod p) + ((q - n : ℕ) : ZMod p)) ∈ J
    rw [← Nat.cast_add, show n + (q - n) = q by omega]
    exact hab.symm ▸ hb

/-- Claim 4.9 with its smaller-algebra induction hypothesis discharged down
to the proper minimal subuniverse `I`. -/
theorem exists_distinct_minimal_follower_of_smaller_constantTupleProperty
    [Fintype D] [NeZero p] {t : (Fin k → D) → D} (ht : IsTaylor t)
    (hsmall : CyclicReductions.SmallerConstantTupleProperty k p (Fintype.card D))
    {R : Set (ZMod p → D)} (hshift : TranslationInvariant R) (hclosed : ClosedUnder t R)
    (hfull : ∀ i : ZMod p, coordinateProjection R i = Set.univ)
    (hnot : ¬ ∃ b : D, (fun _ : ZMod p => b) ∈ R)
    {I : Set D} (hI : IsMinimalAbsorbing t Set.univ I) (hIproper : I ≠ Set.univ)
    (n : ℕ) (hn : 0 < n) (hnp : n < p) (hprefix : ∃ a ∈ R, PrefixIn I n a) :
    ∃ J : Set D, IsMinimalAbsorbing t Set.univ J ∧ J ≠ I ∧
      ∃ a ∈ R, PrefixIn I n a ∧ a (n : ZMod p) ∈ J := by
  classical
  have hIcardNat : Nat.card I < Nat.card D := by
    simpa only [Nat.card_coe_set_eq, Set.ncard_univ] using
      Set.ncard_lt_ncard (Set.ssubset_univ_iff.mpr hIproper)
  have hIcard : Fintype.card I < Fintype.card D := by
    simpa only [Nat.card_eq_fintype_card] using hIcardNat
  have hIconstant := hsmall I (restrictedOperation hI.absorbs.closed) hIcard
    (isTaylor_restrictedOperation hI.absorbs.closed ht)
  apply exists_distinct_minimal_follower hshift hclosed hfull hI n hn hnp hprefix
  intro hall
  exact hnot (constant_of_nonempty_subuniverse_restriction hI.absorbs.closed
    hIconstant R hshift hclosed hall)

end ImpDichotomy.CyclicFollowers
