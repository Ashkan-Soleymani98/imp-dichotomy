import ImpDichotomy.CSP.QuotientPinClosure

/-!
# CheckTuple from actual flattened quotient pins and strictly smaller CSP calls

The Boolean query uses the actual unary pin Finsets. Its meaning is the
projection of actual original CSP solutions onto the selected quotient
coordinates. Only the original nonlinked instance supplies cycle and
incidence hypotheses. No same-domain membership oracle is assumed.
-/

namespace ImpDichotomy.CSP.HeterogeneousAffine.CoordinatePins

open Algebra Relations ScopedInstance Heterogeneous

variable {D : Type} [Fintype D] [DecidableEq D] {n m r : ℕ} {w : (Fin r→D)→D}
    (B : ClosedDomains (X := Fin n) w)
    (P : System (Fin n) (fun x => (B.domains x : Set D)) m)
    {Q : Fin n→Type} {v : ∀ x,(Fin r→Q x)→Q x}
    (W : ∀ x,LinearWitness (v x)) (q : ∀ x,OperationHom (B.operation x) (v x))

noncomputable def checkTuple (root : Fin n)
    (solve : ScopedInstance (Fin n) D→Bool)
    (selected : Finset (Fin (Fintype.card (Coordinate W))))
    (t : ∀ j,ZMod (prime W j)) : Bool :=
  P.solvePinnedNonlinkedFromRoot B (domains B W q selected t) root solve

omit [Fintype D] in
theorem pinned_solutions_iff_projection
    (selected : Finset (Fin (Fintype.card (Coordinate W)))) (t : ∀ j,ZMod (prime W j)) :
    (P.restrictedSolutions (fun x => {a | a.val∈domains B W q selected t x})).Nonempty ↔
      ∃ a∈P.Solutions,∀ j∈selected,flatten W (fun x => q x (a x)) j=t j := by
  constructor
  · rintro ⟨a,ha,hpin⟩
    exact ⟨a,ha,(respects_domains_iff_flatten B W q selected t a).mp hpin⟩
  · rintro ⟨a,ha,hpin⟩
    exact ⟨a,ha,(respects_domains_iff_flatten B W q selected t a).mpr hpin⟩

theorem exists_correct_checkTuple_root
    (hP : P.PreservedBy (fun x => B.operation x)) (hr : 0<r)
    (hcycle : P.IsPathCycleConsistent) (hw : IsIdempotent w)
    (hnf : ¬P.toScoped.IsFragmented) (hnl : ¬P.IsLinked)
    (hq : ∀ x,Function.Surjective (q x))
    (solve : ScopedInstance (Fin n) D→Bool)
    (hIH : ∀ R : ScopedInstance (Fin n) D,R.maxDomainSize<P.toScoped.maxDomainSize →
      (∀ y,IsSubuniverse w (R.domains y : Set D)) →
      (∀ C∈R.constraints,IsSubuniverse (powerOperation w) (C.table : Set (C.scope→D))) →
      (solve R=true ↔ R.Solutions.Nonempty)) :
    ∃ root,P.Occurs root ∧
      (∀ (selected : Finset (Fin (Fintype.card (Coordinate W)))) (t : ∀ j,ZMod (prime W j)),
        checkTuple B P W q root solve selected t=true ↔
          ∃ a∈P.Solutions,∀ j∈selected,flatten W (fun x => q x (a x)) j=t j) ∧
      (∀ selected t,∀ c : (B.domains root : Set D),
        (P.pinnedNonlinkedInput (domains B W q selected t) root c).maxDomainSize<P.toScoped.maxDomainSize) := by
  obtain ⟨root,hroot,hcorrect,hsmall,_⟩ :=
    P.exists_correct_pinned_nonlinked_search B hP hr hcycle hw hnf hnl solve hIH
  refine ⟨root,hroot,?_,?_⟩
  · intro selected t
    exact (hcorrect (domains B W q selected t) (domains_subset B W q selected t)
      (domains_closed B W q selected t hw hq)).trans (pinned_solutions_iff_projection B P W q selected t)
  · intro selected t c
    exact hsmall _ c

end ImpDichotomy.CSP.HeterogeneousAffine.CoordinatePins
