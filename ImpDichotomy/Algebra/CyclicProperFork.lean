import ImpDichotomy.Algebra.CyclicFollowers
import ImpDichotomy.Algebra.CyclicAbsorbingRelations
import ImpDichotomy.Algebra.AbsorbingRelationForks

/-!
# Linked extension relations in the proper-absorber case

Barto--Kozik Claim 4.11. The preceding product-minimality induction
hypothesis turns a fork between different minimal absorbers into an actual
fork over one fixed prefix, and simplicity then gives linkedness.
-/

namespace ImpDichotomy.CyclicProperFork

open Algebra CyclicCriterion CyclicLifting CyclicFollowers CyclicProjections
open CyclicAbsorbingRelations CyclicForks

variable {D : Type} {k p : ℕ}

def productSubset {n : ℕ} (sets : Fin n → Set D) : Set (Fin n → D) :=
  {a | ∀ i, a i ∈ sets i}

def MinimalProductProperty (t : (Fin k → D) → D) (R : Set (ZMod p → D)) (n : ℕ) : Prop :=
  ∀ sets : Fin n → Set D, (∀ i, IsMinimalAbsorbing t Set.univ (sets i)) →
    (∃ a ∈ prefixSet R n, a ∈ productSubset sets) →
      IsMinimalAbsorbing (powerOperation t) (prefixSet R n) (productSubset sets)

def interiorPositions (n : ℕ) : Set (ZMod p) :=
  {q | ∃ i : Fin n, q = (i.val : ZMod p) ∧ i.val ≠ 0}

theorem natCast_sub_one (q : ℕ) (hq : 0 < q) :
    (q : ZMod p) + -1 = ((q - 1 : ℕ) : ZMod p) := by
  have hsum : ((q - 1 : ℕ) : ZMod p) + 1 = (q : ZMod p) := by
    have hnat : q - 1 + 1 = q := Nat.sub_add_cancel (by omega : 1 ≤ q)
    simpa only [Nat.cast_add, Nat.cast_one] using congrArg (fun r : ℕ => (r : ZMod p)) hnat
  calc
    _ = (((q - 1 : ℕ) : ZMod p) + 1) + -1 := congrArg (fun z => z + -1) hsum.symm
    _ = _ := by abel

theorem extensionRelation_isLinked_of_proper_minimal_power [Fintype D] [NeZero p]
    (hp : p.Prime) (hsize : Fintype.card D < p) {t : (Fin k → D) → D}
    (hk : 0 < k) (ht : IsTaylor t) (hsimple : IsSimple t)
    (hsmall : CyclicReductions.SmallerConstantTupleProperty k p (Fintype.card D))
    {R : Set (ZMod p → D)} (hne : R.Nonempty)
    (hshift : TranslationInvariant R) (hclosed : ClosedUnder t R)
    (hfull : ∀ i : ZMod p, coordinateProjection R i = Set.univ)
    (hnot : ¬ ∃ b : D, (fun _ : ZMod p => b) ∈ R)
    {I : Set D} (hI : IsMinimalAbsorbing t Set.univ I) (hIproper : I ≠ Set.univ)
    (n : ℕ) (hn : 0 < n) (hnp : n < p) (hprefix : ∃ a ∈ R, PrefixIn I n a)
    (hP2 : MinimalProductProperty t R n) : IsLinked (extensionRelation R n) := by
  classical
  let positions : Set (ZMod p) := interiorPositions n
  let F := offsetRelation R (n : ZMod p)
  let S := constrainedOffsetRelation R I positions (n : ZMod p)
  have hnzero : (n : ZMod p) ≠ 0 := by
    intro hzero
    have hval := ZMod.val_natCast_of_lt hnp
    rw [hzero, ZMod.val_zero] at hval
    omega
  have hFsub : IsSubdirect F := offsetRelation_subdirect hshift (hfull 0) _
  have hFlinked : IsLinked F := offsetRelation_isLinked hp hsize hsimple hne
    hshift hclosed (hfull 0) hnot _ hnzero
  have hSabs : Absorbs (productOperation t t) F S :=
    constrainedOffsetRelation_absorbs hclosed hI.absorbs positions _
  obtain ⟨J, hJ, hJI, a, ha, haI, hanJ⟩ :=
    exists_distinct_minimal_follower_of_smaller_constantTupleProperty ht hsmall
      hshift hclosed hfull hnot hI hIproper n hn hnp hprefix
  have haS : (a 0, a (n : ZMod p)) ∈ S := by
    refine ⟨a, ha, rfl, rfl, ?_⟩
    rintro q ⟨i, rfl, hi⟩
    exact haI i
  obtain ⟨b, hb, hbI⟩ := hprefix
  have hbS : (rotate (-1) b 0, rotate (-1) b (n : ZMod p)) ∈ S := by
    refine ⟨rotate (-1) b, hshift b hb _, rfl, rfl, ?_⟩
    rintro q ⟨i, rfl, hi⟩
    have himinus : i.val - 1 < n := by omega
    have h := hbI ⟨i.val - 1, himinus⟩
    simpa only [rotate, natCast_sub_one i.val (by omega : 0 < i.val)] using h
  have hbend : rotate (-1) b (n : ZMod p) ∈ I := by
    have h := hbI ⟨n - 1, by omega⟩
    simpa only [rotate, natCast_sub_one n hn] using h
  obtain ⟨W, U, V, hW, hU, hV, hUV, w, hw, u, hu, v, hv, hwu, hwv⟩ :=
    exists_minimal_fork_in_absorbing_subrelation hk ht ht.1 hFsub hFlinked hSabs
      hJ hI hJI hanJ hbend
      ⟨a 0, Set.mem_univ _, haS⟩ ⟨rotate (-1) b 0, Set.mem_univ _, hbS⟩
  obtain ⟨a, ha, ha0, han, haI⟩ := hwu
  obtain ⟨b, hb, hb0, hbn, hbI⟩ := hwv
  let sets : Fin n → Set D := fun i => if i.val = 0 then W else I
  have hsets (i : Fin n) : IsMinimalAbsorbing t Set.univ (sets i) := by
    by_cases hi : i.val = 0
    · simpa only [sets, if_pos hi] using hW
    · simpa only [sets, if_neg hi] using hI
  have haSets : prefixTuple n a ∈ productSubset sets := by
    intro i
    by_cases hi : i.val = 0
    · change a (i.val : ZMod p) ∈ sets i
      simpa only [sets, if_pos hi, hi, Nat.cast_zero, ha0] using hw
    · simpa only [prefixTuple, sets, if_neg hi] using haI (i.val : ZMod p) ⟨i, rfl, hi⟩
  have hbSets : prefixTuple n b ∈ productSubset sets := by
    intro i
    by_cases hi : i.val = 0
    · change b (i.val : ZMod p) ∈ sets i
      simpa only [sets, if_pos hi, hi, Nat.cast_zero, hb0] using hw
    · simpa only [prefixTuple, sets, if_neg hi] using hbI (i.val : ZMod p) ⟨i, rfl, hi⟩
  have hM : IsMinimalAbsorbing (powerOperation t) (prefixSet R n) (productSubset sets) :=
    hP2 sets hsets ⟨prefixTuple n a, ⟨a, ha, rfl⟩, haSets⟩
  have hMsubtype := IsMinimalAbsorbing.subtype (prefixSet_isSubuniverse hclosed n) hM
  let x : prefixSet R n := ⟨prefixTuple n a, a, ha, rfl⟩
  let y : prefixSet R n := ⟨prefixTuple n b, b, hb, rfl⟩
  have hScompatible := extensionRelation_compatible hclosed n
  have hSsub := extensionRelation_subdirect hshift (hfull 0) n
  have hinter : ∃ a' ∈ subtypeSubset (prefixSet R n) (productSubset sets),
      ∃ b' ∈ V, (a', b') ∈ extensionRelation R n :=
    ⟨y, hbSets, v, hv, b, hb, rfl, hbn⟩
  have hsubMV := IsMinimalAbsorbing.subdirect_restriction hScompatible hSsub hMsubtype hV hinter
  obtain ⟨v', hv'⟩ := hsubMV.1 ⟨x, haSets⟩
  have hfirst : (x, u) ∈ extensionRelation R n := ⟨a, ha, rfl, han⟩
  have hsecond : (x, v'.val) ∈ extensionRelation R n := hv'
  have hneUV : u ≠ v'.val := by
    intro heq
    apply hUV
    exact hU.eq_of_inter_nonempty hV ⟨u, hu, heq.symm ▸ v'.property⟩
  exact isLinked_of_fork_of_simple_right hsimple hScompatible hSsub hfirst hsecond hneUV

/-- Claim 4.11, combining its full-power and proper-absorber cases. -/
theorem extensionRelation_isLinked_of_minimal_power [Fintype D] [NeZero p]
    (hp : p.Prime) (hsize : Fintype.card D < p) {t : (Fin k → D) → D}
    (hk : 0 < k) (ht : IsTaylor t) (hsimple : IsSimple t)
    (hsmall : CyclicReductions.SmallerConstantTupleProperty k p (Fintype.card D))
    {R : Set (ZMod p → D)} (hne : R.Nonempty)
    (hshift : TranslationInvariant R) (hclosed : ClosedUnder t R)
    (hfull : ∀ i : ZMod p, coordinateProjection R i = Set.univ)
    (hnot : ¬ ∃ b : D, (fun _ : ZMod p => b) ∈ R)
    {I : Set D} (hI : IsMinimalAbsorbing t Set.univ I)
    (n : ℕ) (hn : 0 < n) (hnp : n < p)
    (hpower : IsMinimalAbsorbing (powerOperation t) (prefixSet R n) (powerSubset I (Fin n)))
    (hP2 : MinimalProductProperty t R n) : IsLinked (extensionRelation R n) := by
  classical
  by_cases hIuniv : I = Set.univ
  · have hprefixFull (a : Fin n → D) : ∃ v ∈ R, prefixTuple n v = a := by
      have haI : a ∈ powerSubset I (Fin n) := fun _ => hIuniv.symm ▸ Set.mem_univ _
      exact hpower.absorbs.subset haI
    exact extensionRelation_isLinked_of_prefix_full hp hsize hsimple hne hshift hclosed
      n hn hprefixFull hnot
  · have hprefix : ∃ a ∈ R, PrefixIn I n a := by
      obtain ⟨a, haI⟩ := hpower.nonempty
      obtain ⟨v, hv, hva⟩ := hpower.absorbs.subset haI
      refine ⟨v, hv, ?_⟩
      intro i
      have hi : v (i.val : ZMod p) = a i := congrFun hva i
      exact hi.symm ▸ haI i
    exact extensionRelation_isLinked_of_proper_minimal_power hp hsize hk ht hsimple hsmall
      hne hshift hclosed hfull hnot hI hIuniv n hn hnp hprefix hP2

end ImpDichotomy.CyclicProperFork
