import ImpDichotomy.Algebra.CyclicFollowers

/-!
# Reversing cyclic relations

The symmetric predecessor conclusion following Barto--Kozik Claim 4.9.
-/

namespace ImpDichotomy.CyclicReversal

open Algebra CyclicCriterion CyclicLifting CyclicFollowers

variable {D : Type} {k p : ℕ}

def reverseTuple (a : ZMod p → D) : ZMod p → D := fun i => a (-i)

def reverseRelation (R : Set (ZMod p → D)) : Set (ZMod p → D) := reverseTuple '' R

theorem reverseRelation_translationInvariant {R : Set (ZMod p → D)}
    (hshift : TranslationInvariant R) : TranslationInvariant (reverseRelation R) := by
  rintro a ⟨b, hb, rfl⟩ s
  refine ⟨rotate (-s) b, hshift b hb _, ?_⟩
  funext i
  change b (-i + -s) = b (-(i + s))
  rw [neg_add]

theorem reverseRelation_closedUnder {t : (Fin k → D) → D}
    {R : Set (ZMod p → D)} (hclosed : ClosedUnder t R) :
    ClosedUnder t (reverseRelation R) := by
  classical
  intro a ha
  choose b hb hba using ha
  refine ⟨fun i => t (fun j => b j i), hclosed b hb, ?_⟩
  funext i
  exact congrArg t (funext (fun j => congrFun (hba j) i))

theorem reverseRelation_projection_eq (R : Set (ZMod p → D)) (i : ZMod p) :
    coordinateProjection (reverseRelation R) i = coordinateProjection R (-i) := by
  apply Set.Subset.antisymm
  · rintro c ⟨a, ⟨b, hb, rfl⟩, hai⟩
    exact ⟨b, hb, hai⟩
  · rintro c ⟨b, hb, hbi⟩
    exact ⟨reverseTuple b, ⟨b, hb, rfl⟩, hbi⟩

theorem reverseRelation_no_constant {R : Set (ZMod p → D)}
    (hnot : ¬ ∃ b : D, (fun _ : ZMod p => b) ∈ R) :
    ¬ ∃ b : D, (fun _ : ZMod p => b) ∈ reverseRelation R := by
  rintro ⟨b, a, ha, hab⟩
  apply hnot
  refine ⟨b, ?_⟩
  have heq : a = fun _ => b := by
    funext i
    simpa only [reverseTuple, neg_neg] using congrFun hab (-i)
  exact heq ▸ ha

theorem reverseRelation_prefix_nonempty
    {R : Set (ZMod p → D)} (hshift : TranslationInvariant R) {I : Set D}
    (n : ℕ) (hn : 0 < n) (hprefix : ∃ a ∈ R, PrefixIn I n a) :
    ∃ a ∈ reverseRelation R, PrefixIn I n a := by
  obtain ⟨a, ha, haI⟩ := hprefix
  refine ⟨reverseTuple (rotate ((n - 1 : ℕ) : ZMod p) a),
    ⟨_, hshift a ha _, rfl⟩, ?_⟩
  intro i
  have hi : n - 1 - i.val < n := by omega
  have h := haI ⟨n - 1 - i.val, hi⟩
  have hcast : -(i.val : ZMod p) + ((n - 1 : ℕ) : ZMod p) =
      ((n - 1 - i.val : ℕ) : ZMod p) := by
    have heq : i.val + (n - 1 - i.val) = n - 1 := by omega
    have hsum : (i.val : ZMod p) + ((n - 1 - i.val : ℕ) : ZMod p) =
        ((n - 1 : ℕ) : ZMod p) := by rw [← Nat.cast_add, heq]
    calc
      _ = -(i.val : ZMod p) + ((i.val : ZMod p) +
          ((n - 1 - i.val : ℕ) : ZMod p)) := congrArg (fun z => -(i.val : ZMod p) + z) hsum.symm
      _ = _ := by abel
  simpa only [reverseTuple, rotate, hcast] using h

/-- The predecessor version of Claim 4.9's distinct-follower conclusion. -/
theorem exists_distinct_minimal_predecessor_of_smaller_constantTupleProperty
    [Fintype D] [NeZero p] {t : (Fin k → D) → D} (ht : IsTaylor t)
    (hsmall : CyclicReductions.SmallerConstantTupleProperty k p (Fintype.card D))
    {R : Set (ZMod p → D)} (hshift : TranslationInvariant R) (hclosed : ClosedUnder t R)
    (hfull : ∀ i : ZMod p, coordinateProjection R i = Set.univ)
    (hnot : ¬ ∃ b : D, (fun _ : ZMod p => b) ∈ R)
    {I : Set D} (hI : IsMinimalAbsorbing t Set.univ I) (hIproper : I ≠ Set.univ)
    (n : ℕ) (hn : 0 < n) (hnp : n < p) (hprefix : ∃ a ∈ R, PrefixIn I n a) :
    ∃ J : Set D, IsMinimalAbsorbing t Set.univ J ∧ J ≠ I ∧
      ∃ a ∈ R, a 0 ∈ J ∧ ∀ i : Fin n, a ((i.val + 1 : ℕ) : ZMod p) ∈ I := by
  have hrevFull (i : ZMod p) : coordinateProjection (reverseRelation R) i = Set.univ :=
    (reverseRelation_projection_eq R i).trans (hfull (-i))
  obtain ⟨J, hJ, hJI, w, hw, hwI, hwn⟩ :=
    exists_distinct_minimal_follower_of_smaller_constantTupleProperty ht hsmall
      (reverseRelation_translationInvariant hshift) (reverseRelation_closedUnder hclosed)
      hrevFull (reverseRelation_no_constant hnot) hI hIproper n hn hnp
      (reverseRelation_prefix_nonempty hshift n hn hprefix)
  obtain ⟨a, ha, rfl⟩ := hw
  refine ⟨J, hJ, hJI, rotate (-(n : ZMod p)) a, hshift a ha _, ?_, ?_⟩
  · simpa only [rotate, reverseTuple, zero_add] using hwn
  · intro i
    have hi : n - 1 - i.val < n := by omega
    have h := hwI ⟨n - 1 - i.val, hi⟩
    have hcast : ((i.val + 1 : ℕ) : ZMod p) + -(n : ZMod p) =
        -((n - 1 - i.val : ℕ) : ZMod p) := by
      have heq : (i.val + 1) + (n - 1 - i.val) = n := by omega
      have hsum : ((i.val + 1 : ℕ) : ZMod p) +
          ((n - 1 - i.val : ℕ) : ZMod p) = (n : ZMod p) := by rw [← Nat.cast_add, heq]
      calc
        _ = ((i.val + 1 : ℕ) : ZMod p) +
            -(((i.val + 1 : ℕ) : ZMod p) + ((n - 1 - i.val : ℕ) : ZMod p)) :=
          congrArg (fun z => ((i.val + 1 : ℕ) : ZMod p) + -z) hsum.symm
        _ = _ := by abel
    simpa only [rotate, reverseTuple, hcast] using h

end ImpDichotomy.CyclicReversal
