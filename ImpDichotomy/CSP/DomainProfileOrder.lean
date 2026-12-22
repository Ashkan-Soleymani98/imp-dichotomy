import ImpDichotomy.CSP.ReductionStrategy
import Mathlib.Data.Fintype.Powerset
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Data.Finset.Max

/-!
# A duplication-invariant rank for source9's distinct-domain profiles

Only distinct finite subsets occur in a domain profile.  Using a base
larger than the total number of subsets of the fixed carrier makes the
sum of cardinality weights respect every highest-cardinality removal.
Copies of variables leave the family unchanged when their parent map
covers the old variables, and otherwise can only decrease the rank.
The strict-reduction lemma isolates the actual minimality consequence:
when one occurrence of an old domain shrinks, all its occurrences shrink.
-/

namespace ImpDichotomy.CSP.DomainProfile

open scoped BigOperators

variable {D X Y : Type} [Fintype D] [DecidableEq D]

def base : ℕ := 2 ^ Fintype.card D + 1

omit [DecidableEq D] in
theorem base_pos : 0 < base (D := D) := by simp [base]

def rank (F : Finset (Finset D)) : ℕ := ∑ S ∈ F, base (D := D) ^ S.card

def family [DecidableEq X] (vars : Finset X) (domains : X → Finset D) : Finset (Finset D) :=
  vars.image domains

def domainRank [DecidableEq X] (vars : Finset X) (domains : X → Finset D) : ℕ :=
  rank (family vars domains)

omit [Fintype D] in
theorem family_reindex_subset [DecidableEq X] [DecidableEq Y]
    (vars : Finset X) (copies : Finset Y) (parent : Y → X) (domains : X → Finset D)
    (hparent : ∀ y ∈ copies, parent y ∈ vars) :
    family copies (domains ∘ parent) ⊆ family vars domains := by
  rintro S hS
  obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hS
  exact Finset.mem_image.mpr ⟨parent y, hparent y hy, rfl⟩

omit [Fintype D] in
theorem family_reindex_eq [DecidableEq X] [DecidableEq Y]
    (vars : Finset X) (copies : Finset Y) (parent : Y → X) (domains : X → Finset D)
    (hparent : ∀ y ∈ copies, parent y ∈ vars)
    (honto : ∀ x ∈ vars, ∃ y ∈ copies, parent y = x) :
    family copies (domains ∘ parent) = family vars domains := by
  apply Finset.Subset.antisymm (family_reindex_subset vars copies parent domains hparent)
  rintro S hS
  obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hS
  obtain ⟨y, hy, hxy⟩ := honto x hx
  exact Finset.mem_image.mpr ⟨y, hy, congrArg domains hxy⟩

omit [DecidableEq D] in
theorem rank_mono {F G : Finset (Finset D)} (h : F ⊆ G) : rank F ≤ rank G :=
  Finset.sum_le_sum_of_subset h

theorem domainRank_reindex_le [DecidableEq X] [DecidableEq Y]
    (vars : Finset X) (copies : Finset Y) (parent : Y → X) (domains : X → Finset D)
    (hparent : ∀ y ∈ copies, parent y ∈ vars) :
    domainRank copies (domains ∘ parent) ≤ domainRank vars domains :=
  rank_mono (family_reindex_subset vars copies parent domains hparent)

theorem domainRank_reindex_eq [DecidableEq X] [DecidableEq Y]
    (vars : Finset X) (copies : Finset Y) (parent : Y → X) (domains : X → Finset D)
    (hparent : ∀ y ∈ copies, parent y ∈ vars)
    (honto : ∀ x ∈ vars, ∃ y ∈ copies, parent y = x) :
    domainRank copies (domains ∘ parent) = domainRank vars domains := by
  unfold domainRank
  rw [family_reindex_eq vars copies parent domains hparent honto]

omit [DecidableEq D] in
theorem small_weight_sum_lt (F : Finset (Finset D)) (r : ℕ)
    (hsmall : ∀ S ∈ F, S.card < r) : rank F < base (D := D) ^ r := by
  by_cases hr : r = 0
  · have hF : F = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro S hS
      have := hsmall S hS
      omega
    simp [hF, rank, hr]
  · have hrpos : 0 < r := Nat.pos_of_ne_zero hr
    have hcard : F.card ≤ 2 ^ Fintype.card D := by
      simpa only [Fintype.card_finset] using (Finset.card_le_univ F)
    have hsum : rank F ≤ F.card * base (D := D) ^ (r - 1) := by
      calc
        rank F ≤ ∑ _S ∈ F, base (D := D) ^ (r - 1) := by
          apply Finset.sum_le_sum
          intro S hS
          exact Nat.pow_le_pow_right base_pos (by have := hsmall S hS; omega)
        _ = _ := by simp
    have hlt : F.card < base (D := D) := by unfold base; omega
    have hp : 0 < base (D := D) ^ (r - 1) := pow_pos base_pos _
    have hmul := Nat.mul_lt_mul_of_pos_right hlt hp
    have heq : base (D := D) * base (D := D) ^ (r - 1) = base (D := D) ^ r := by
      rw [← pow_succ']
      congr 1
      omega
    exact hsum.trans_lt (heq ▸ hmul)

theorem rank_lt_of_threshold (F G : Finset (Finset D)) (r : ℕ)
    (hnew : ∀ S ∈ G, S ∈ F ∨ S.card < r)
    (hremoved : ∃ S ∈ F, S.card = r ∧ S ∉ G) : rank G < rank F := by
  obtain ⟨S, hSF, hcard, hSG⟩ := hremoved
  have hsmall : rank (G \ F) < base (D := D) ^ r :=
    small_weight_sum_lt _ r (by
      intro T hT
      obtain ⟨hTG, hTF⟩ := Finset.mem_sdiff.mp hT
      exact (hnew T hTG).resolve_left hTF)
  have hlarge : base (D := D) ^ r ≤ rank (F \ G) := by
    rw [← hcard]
    change base (D := D) ^ S.card ≤ ∑ T ∈ F \ G, base (D := D) ^ T.card
    exact Finset.single_le_sum (f := fun T : Finset D => base (D := D) ^ T.card)
      (fun _ _ => Nat.zero_le _) (Finset.mem_sdiff.mpr ⟨hSF, hSG⟩)
  have hF := Finset.sum_inter_add_sum_diff F G (fun T : Finset D => base (D := D) ^ T.card)
  have hG := Finset.sum_inter_add_sum_diff G F (fun T : Finset D => base (D := D) ^ T.card)
  rw [Finset.inter_comm G F] at hG
  unfold rank at hsmall hlarge ⊢
  omega

theorem domainRank_lt_of_uniform_shrinking [DecidableEq X]
    (vars : Finset X) (A B : X → Finset D)
    (hsub : ∀ x ∈ vars, B x ⊆ A x)
    (hproper : ∃ x ∈ vars, B x ≠ A x)
    (huniform : ∀ x ∈ vars, ∀ y ∈ vars, A x = A y → B x ≠ A x → B y ≠ A y) :
    domainRank vars B < domainRank vars A := by
  classical
  let changed := vars.filter (fun x => B x ≠ A x)
  have hchanged : changed.Nonempty := by
    obtain ⟨x, hx, hne⟩ := hproper
    exact ⟨x, Finset.mem_filter.mpr ⟨hx, hne⟩⟩
  obtain ⟨x, hx, hmax⟩ := changed.exists_max_image (fun y => (A y).card) hchanged
  obtain ⟨hxvars, hxne⟩ := Finset.mem_filter.mp hx
  have hcard (y : X) (hy : y ∈ vars) (hyne : B y ≠ A y) :
      (B y).card < (A x).card := by
    have hychanged : y ∈ changed := Finset.mem_filter.mpr ⟨hy, hyne⟩
    have hstrict : B y ⊂ A y := Finset.ssubset_iff_subset_ne.mpr ⟨hsub y hy, hyne⟩
    exact (Finset.card_lt_card hstrict).trans_le (hmax y hychanged)
  apply rank_lt_of_threshold (family vars A) (family vars B) (A x).card
  · intro S hS
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hS
    by_cases hyne : B y = A y
    · exact Or.inl (Finset.mem_image.mpr ⟨y, hy, hyne.symm⟩)
    · exact Or.inr (hcard y hy hyne)
  · refine ⟨A x, Finset.mem_image.mpr ⟨x, hxvars, rfl⟩, rfl, ?_⟩
    intro hm
    obtain ⟨y, hy, hBy⟩ := Finset.mem_image.mp hm
    by_cases hyne : B y = A y
    · have hA : A x = A y := hBy.symm.trans hyne
      exact huniform x hxvars y hy hA hxne hyne
    · have hlt := hcard y hy hyne
      rw [hBy] at hlt
      omega

end ImpDichotomy.CSP.DomainProfile
