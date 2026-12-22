import ImpDichotomy.CSP.IndependentPrefixRecursion

/-!
# Actual nonlinked solution-image equations from strictly smaller CSP calls

The maintained independent-prefix hypotheses are discharged by the finite
coordinate recursion. Empty solution sets are returned as `none` before
any coordinate learner. Every stored equation is an actual output of the
checked membership-query learner.

All finite quotient/chart and linked-path numbering remain mathematical,
noncomputable data here; no machine runtime claim is made.
-/

namespace ImpDichotomy.CSP.HeterogeneousAffine.CoordinatePins

open Algebra Relations ScopedInstance Heterogeneous AffineLearning

variable {D : Type} [Fintype D] [DecidableEq D] {n m r : ℕ} {w : (Fin r→D)→D}
    (B : ClosedDomains (X := Fin n) w)
    (P : System (Fin n) (fun x => (B.domains x : Set D)) m)
    {Q : Fin n→Type} {v : ∀ x,(Fin r→Q x)→Q x}
    (W : ∀ x,LinearWitness (v x)) (q : ∀ x,OperationHom (B.operation x) (v x))

noncomputable def findEquationsNonlinked (root : Fin n)
    (solve : ScopedInstance (Fin n) D→Bool) (alphabet : CoordinateAlphabets W) :=
  learnCoordinateImage W (checkTuple B P W q root solve) alphabet

theorem exists_correct_findEquationsNonlinked
    (hP : P.PreservedBy (fun x => B.operation x)) (hr : 2≤r)
    (hcycle : P.IsPathCycleConsistent) (hw : IsIdempotent w)
    (hnf : ¬P.toScoped.IsFragmented) (hnl : ¬P.IsLinked)
    (hq : ∀ x,Function.Surjective (q x))
    (solve : ScopedInstance (Fin n) D→Bool)
    (hIH : ∀ R : ScopedInstance (Fin n) D,R.maxDomainSize<P.toScoped.maxDomainSize →
      (∀ y,IsSubuniverse w (R.domains y : Set D)) →
      (∀ C∈R.constraints,IsSubuniverse (powerOperation w) (C.table : Set (C.scope→D))) →
      (solve R=true ↔ R.Solutions.Nonempty))
    (alphabet : CoordinateAlphabets W) (complete : ∀ j z,z∈alphabet j) :
    ∃ root,P.Occurs root ∧
      (∀ t,LearnedImageHolds W (findEquationsNonlinked B P W q root solve alphabet) t ↔
        t∈solutionCoordinates B W q '' P.Solutions) ∧
      (findEquationsNonlinked B P W q root solve alphabet=none ↔ ¬P.Solutions.Nonempty) ∧
      (∀ s,findEquationsNonlinked B P W q root solve alphabet=some s →
        IndependentPrefixInvariant W B P q s ∧ s.processed=Finset.univ ∧
          s.equations.length≤Fintype.card (Coordinate W)) ∧
      (∀ selected t,∀ c : (B.domains root : Set D),
        (P.pinnedNonlinkedInput (domains B W q selected t) root c).maxDomainSize<P.toScoped.maxDomainSize) := by
  obtain ⟨root,hroot,hquery,hsmall⟩ := exists_correct_checkTuple_root B P W q hP
    (by omega) hcycle hw hnf hnl hq solve hIH
  exact ⟨root,hroot,
    learnCoordinateImage_correct W (checkTuple B P W q root solve) alphabet B P q hquery complete hP hr,
    learnCoordinateImage_none_iff W (checkTuple B P W q root solve) alphabet B P q hquery,
    learnCoordinateImage_some_invariant W (checkTuple B P W q root solve) alphabet B P q hquery complete hP hr,
    hsmall⟩

end ImpDichotomy.CSP.HeterogeneousAffine.CoordinatePins

namespace ImpDichotomy.CSP.HeterogeneousAffine.LinearKernelCoordinates

open Algebra Relations ScopedInstance Heterogeneous CoordinatePins

variable {D : Type} [Fintype D] [DecidableEq D] {n m r : ℕ} {w : (Fin r→D)→D}
    (B : ClosedDomains (X := Fin n) w)
    (P : System (Fin n) (fun x => (B.domains x : Set D)) m)
    (hne : ∀ x,(B.domains x).Nonempty) (hr : 2≤r)

theorem exists_correct_actual_kernel_equations
    (hP : P.PreservedBy (fun x => B.operation x))
    (hcycle : P.IsPathCycleConsistent) (hw : IsIdempotent w)
    (hnf : ¬P.toScoped.IsFragmented) (hnl : ¬P.IsLinked)
    (solve : ScopedInstance (Fin n) D→Bool)
    (hIH : ∀ R : ScopedInstance (Fin n) D,R.maxDomainSize<P.toScoped.maxDomainSize →
      (∀ y,IsSubuniverse w (R.domains y : Set D)) →
      (∀ C∈R.constraints,IsSubuniverse (powerOperation w) (C.table : Set (C.scope→D))) →
      (solve R=true ↔ R.Solutions.Nonempty))
    (alphabet : CoordinateAlphabets (witness B hne hr)) (complete : ∀ j z,z∈alphabet j) :
    ∃ root,P.Occurs root ∧
      (∀ t,LearnedImageHolds (witness B hne hr)
        (findEquationsNonlinked B P (witness B hne hr) (quotient B) root solve alphabet) t ↔
          t∈solutionCoordinates B (witness B hne hr) (quotient B) '' P.Solutions) ∧
      (findEquationsNonlinked B P (witness B hne hr) (quotient B) root solve alphabet=none ↔
        ¬P.Solutions.Nonempty) ∧
      (∀ s,findEquationsNonlinked B P (witness B hne hr) (quotient B) root solve alphabet=some s →
        IndependentPrefixInvariant (witness B hne hr) B P (quotient B) s ∧ s.processed=Finset.univ ∧
          s.equations.length≤Fintype.card (Coordinate (witness B hne hr))) ∧
      (∀ selected t,∀ c : (B.domains root : Set D),
        (P.pinnedNonlinkedInput (domains B (witness B hne hr) (quotient B) selected t) root c).maxDomainSize<
          P.toScoped.maxDomainSize) := by
  exact exists_correct_findEquationsNonlinked B P (witness B hne hr) (quotient B) hP hr hcycle hw hnf hnl
    (quotient_surjective B) solve hIH alphabet complete

end ImpDichotomy.CSP.HeterogeneousAffine.LinearKernelCoordinates
