import ImpDichotomy.CSP.NonlinkedPinnedQueries

/-!
# Source SolveNonlinked and its arbitrary partial-unary-query bridge

One original nonlinked root works for every unary query. Restrictions
may destroy cycle consistency; only the original system is required to
be cycle-consistent and nonfragmented. Recursive inputs are all strictly
smaller in maximum domain size and retain the actual operation invariant.
-/

namespace ImpDichotomy.CSP.Heterogeneous

open Algebra Relations ScopedInstance

variable {D : Type} [Fintype D] [DecidableEq D] {n m r : ℕ} {w : (Fin r→D)→D}
    (B : ClosedDomains (X := Fin n) w)
    (P : System (Fin n) (fun x => (B.domains x : Set D)) m)

theorem System.exists_correct_pinned_nonlinked_search
    (hP : P.PreservedBy (fun x => B.operation x)) (hr : 0<r)
    (hcycle : P.IsPathCycleConsistent) (hw : IsIdempotent w)
    (hnf : ¬P.toScoped.IsFragmented) (hnl : ¬P.IsLinked)
    (solve : ScopedInstance (Fin n) D→Bool)
    (hIH : ∀ Q : ScopedInstance (Fin n) D,Q.maxDomainSize<P.toScoped.maxDomainSize →
      (∀ y,IsSubuniverse w (Q.domains y : Set D)) →
      (∀ C∈Q.constraints,IsSubuniverse (powerOperation w) (C.table : Set (C.scope→D))) →
      (solve Q=true ↔ Q.Solutions.Nonempty)) :
    ∃ x,P.Occurs x ∧
      (∀ G : Fin n→Finset D,(∀ y,G y⊆B.domains y) →
        (∀ y,IsSubuniverse w (G y : Set D)) →
        (P.solvePinnedNonlinkedFromRoot B G x solve=true ↔
          (P.restrictedSolutions (fun y => {a | a.val∈G y})).Nonempty)) ∧
      (∀ G : Fin n→Finset D,∀ c : (B.domains x : Set D),
        (P.pinnedNonlinkedInput G x c).maxDomainSize<P.toScoped.maxDomainSize) ∧
      (P.nonlinkedComponentInputs x).length≤Fintype.card D := by
  obtain ⟨x,hx,a,b,hab⟩ := P.exists_nonlinked_root hnl
  have hpaths : ∀ {y z},P.Occurs y → P.Occurs z → Nonempty (ConstraintPath P y z) :=
    fun hy hz => P.native_path_of_toScoped_not_fragmented hnf hy hz
  refine ⟨x,hx,?_,?_,P.nonlinkedComponentInputs_length_le x⟩
  · intro G hG hGclosed
    exact P.solvePinnedNonlinkedFromRoot_correct_of_smaller B hP hr hcycle hw hpaths
      G hG hGclosed hx hab solve hIH
  · intro G c
    exact P.pinnedNonlinkedInput_maxDomainSize_lt G hcycle hpaths hx hab c

theorem System.exists_correct_nonlinked_search
    (hP : P.PreservedBy (fun x => B.operation x)) (hr : 0<r)
    (hcycle : P.IsPathCycleConsistent) (hw : IsIdempotent w)
    (hnf : ¬P.toScoped.IsFragmented) (hnl : ¬P.IsLinked)
    (solve : ScopedInstance (Fin n) D→Bool)
    (hIH : ∀ Q : ScopedInstance (Fin n) D,Q.maxDomainSize<P.toScoped.maxDomainSize →
      (∀ y,IsSubuniverse w (Q.domains y : Set D)) →
      (∀ C∈Q.constraints,IsSubuniverse (powerOperation w) (C.table : Set (C.scope→D))) →
      (solve Q=true ↔ Q.Solutions.Nonempty)) :
    ∃ x,P.Occurs x ∧
      (P.solvePinnedNonlinkedFromRoot B B.domains x solve=true ↔ P.Solutions.Nonempty) ∧
      (∀ c : (B.domains x : Set D),
        (P.pinnedNonlinkedInput B.domains x c).maxDomainSize<P.toScoped.maxDomainSize) ∧
      (P.nonlinkedComponentInputs x).length≤Fintype.card D := by
  obtain ⟨x,hx,hcorrect,hsmall,hbudget⟩ :=
    P.exists_correct_pinned_nonlinked_search B hP hr hcycle hw hnf hnl solve hIH
  refine ⟨x,hx,?_,hsmall B.domains,hbudget⟩
  have hfull : (P.restrictedSolutions (fun y => {a | a.val∈B.domains y})).Nonempty ↔ P.Solutions.Nonempty :=
    ⟨fun ⟨a,ha,_⟩ => ⟨a,ha⟩,fun ⟨a,ha⟩ => ⟨a,ha,fun y => (a y).property⟩⟩
  exact (hcorrect B.domains (fun _ => Finset.Subset.refl _) B.closed).trans hfull

end ImpDichotomy.CSP.Heterogeneous
