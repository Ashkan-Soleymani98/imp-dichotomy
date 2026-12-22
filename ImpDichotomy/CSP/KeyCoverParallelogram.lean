import ImpDichotomy.CSP.ParallelogramCopies

/-!
# The concrete smaller-instance obligation in source9.5

Replace precisely one selected copied cover by its actual three-copy
parallelogram formula, retaining all other selected covers.  Its actual
finite conjunction is constructed here.  If these particular replacements
remain disjoint from the original background, the proved maximal missing
tuple witnesses force every selected relation to have the parallelogram
property.  The disjointness hypotheses are the concrete source9.9
smaller-final-domain induction obligations, not an assumed rectangularity
or general solver principle.
-/

namespace ImpDichotomy.CSP.OrbitCover.KeyFamily

open Algebra Relations

variable {D Y I : Type} {Γ : Language D} {P₀ : Instance Γ Y} {boundary : I → Y}
    {domains : Domains Y D} {background : Set (FreeValues domains boundary)}
    [Finite I]

noncomputable def threeCopyReplacement (K : KeyFamily P₀ domains boundary background)
    (r : K.relations) (S : Set I) [DecidablePred (fun i => i ∈ S)] :
    Presentation P₀ boundary := by
  classical
  exact FiniteFamily.presentation (fun q : K.relations =>
    if q = r then ParallelogramCopies.presentation (K.cover r) S else K.cover q)

theorem threeCopyReplacement_relation (K : KeyFamily P₀ domains boundary background)
    (hinj : Function.Injective boundary) (r : K.relations) (S : Set I)
    [DecidablePred (fun i => i ∈ S)] :
    (K.threeCopyReplacement r S).relation domains =
      {a | a ∈ parallelogramExtension ((K.cover r).relation domains) S ∧
        ∀ q : K.relations, q ≠ r → a ∈ (K.cover q).relation domains} := by
  classical
  have hfree : Function.Injective (K.cover r).free := by
    intro i j hij
    apply hinj
    exact ((K.cover r).parent_free i).symm.trans
      ((congrArg (K.cover r).parent hij).trans ((K.cover r).parent_free j))
  rw [threeCopyReplacement, FiniteFamily.presentation_relation _ hinj]
  ext a
  change (∀ q : K.relations, a ∈
    (if q = r then ParallelogramCopies.presentation (K.cover r) S else K.cover q).relation domains) ↔ _
  constructor
  · intro h
    constructor
    · have hr : a ∈ (ParallelogramCopies.presentation (K.cover r) S).relation domains := by
        simpa using h r
      rwa [ParallelogramCopies.presentation_relation (K.cover r) hfree] at hr
    · intro q hqr
      simpa only [if_neg hqr] using h q
  · rintro ⟨hr, hother⟩ q
    by_cases hqr : q = r
    · subst q
      rw [if_pos rfl, ParallelogramCopies.presentation_relation (K.cover r) hfree]
      exact hr
    · rw [if_neg hqr]
      exact hother q hqr

theorem parallelogram_of_threeCopy_unsat (K : KeyFamily P₀ domains boundary background)
    (hinj : Function.Injective boundary)
    (hcopy : ∀ (r : K.relations) (S : Set I) [DecidablePred (fun i => i ∈ S)],
      Disjoint background ((K.threeCopyReplacement r S).relation domains)) :
    ∀ r : K.relations, HasParallelogramProperty ((K.cover r).relation domains) := by
  classical
  intro r S _
  by_contra hnot
  have hfree : Function.Injective (K.cover r).free := by
    intro i j hij
    apply hinj
    exact ((K.cover r).parent_free i).symm.trans
      ((congrArg (K.cover r).parent hij).trans ((K.cover r).parent_free j))
  obtain ⟨a, ha, hother, hstrict⟩ := K.weakened r
  have hlarger := ParallelogramCopies.presentation_strict_of_failure
    (K.cover r) hfree domains S hnot
  have hnew := hstrict (ParallelogramCopies.presentation (K.cover r) S) hlarger
  rw [ParallelogramCopies.presentation_relation (K.cover r) hfree] at hnew
  have hm : a ∈ (K.threeCopyReplacement r S).relation domains := by
    rw [threeCopyReplacement_relation K hinj r S]
    exact ⟨hnew, hother⟩
  exact Set.disjoint_left.mp (hcopy r S) ha hm

theorem rectangular_of_threeCopy_unsat [DecidableEq I]
    (K : KeyFamily P₀ domains boundary background) (hinj : Function.Injective boundary)
    (hcopy : ∀ (r : K.relations) (S : Set I) [DecidablePred (fun i => i ∈ S)],
      Disjoint background ((K.threeCopyReplacement r S).relation domains)) :
    ∀ r : K.relations, IsRectangular ((K.cover r).relation domains) :=
  fun r => (K.parallelogram_of_threeCopy_unsat hinj hcopy r).rectangular

end ImpDichotomy.CSP.OrbitCover.KeyFamily
