import ImpDichotomy.CSP.NonlinkedPinnedInputs

/-!
# Actual pinned nonlinked queries with strictly smaller guarded recursion

Unary restrictions are intersected with the ORIGINAL linked components.
Thus no cycle-consistency premise is imposed on the pinned instance.
An empty pinned domain returns false before recursion. Every actual query
has smaller maximum domain size and inherits actual operation closure;
the recursive correctness premise concerns only such smaller inputs.
-/

namespace ImpDichotomy.CSP.Heterogeneous

open Algebra Relations ScopedInstance

variable {D : Type} [Fintype D] [DecidableEq D] {n m r : ℕ} {w : (Fin r→D)→D}
    (B : ClosedDomains (X := Fin n) w)
    (P : System (Fin n) (fun x => (B.domains x : Set D)) m)

theorem System.pinnedNonlinkedInput_domains_closed
    (hP : P.PreservedBy (fun x => B.operation x)) (hr : 0<r)
    (hcycle : P.IsPathCycleConsistent) (hw : IsIdempotent w)
    (G : Fin n→Finset D) (hGclosed : ∀ y,IsSubuniverse w (G y : Set D))
    (x : Fin n) (c : (B.domains x : Set D)) :
    ∀ y,IsSubuniverse w ((P.pinnedNonlinkedInput G x c).domains y : Set D) := by
  intro y
  simpa only [System.pinnedNonlinkedInput,ScopedInstance.withDomains,Finset.coe_inter] using
    (P.nonlinkedComponentInput_domains_closed B hP hr hcycle hw x c y).inter (hGclosed y)

theorem System.pinnedNonlinkedInput_tables_closed
    (hP : P.PreservedBy (fun x => B.operation x)) (G : Fin n→Finset D)
    (x : Fin n) (c : (B.domains x : Set D)) :
    ∀ C∈(P.pinnedNonlinkedInput G x c).constraints,
      IsSubuniverse (powerOperation w) (C.table : Set (C.scope→D)) :=
  P.toScoped_constraints_closed B.closed hP

noncomputable def System.solvePinnedNonlinkedFromRoot
    (G : Fin n→Finset D) (x : Fin n) (solve : ScopedInstance (Fin n) D→Bool) : Bool := by
  classical
  exact if ∀ y,(G y).Nonempty then
    (B.domains x).attach.toList.any (fun c => solve (P.pinnedNonlinkedInput G x c)) else false

set_option maxHeartbeats 1000000 in
theorem System.solvePinnedNonlinkedFromRoot_correct_of_smaller
    (hP : P.PreservedBy (fun x => B.operation x)) (hr : 0<r)
    (hcycle : P.IsPathCycleConsistent) (hw : IsIdempotent w)
    (hpaths : ∀ {y z},P.Occurs y → P.Occurs z → Nonempty (ConstraintPath P y z))
    (G : Fin n→Finset D) (hG : ∀ y,G y⊆B.domains y)
    (hGclosed : ∀ y,IsSubuniverse w (G y : Set D))
    {x : Fin n} (hx : P.Occurs x) {a b : (B.domains x : Set D)}
    (hab : (a,b)∉P.LinkedPairs x x)
    (solve : ScopedInstance (Fin n) D→Bool)
    (hIH : ∀ Q : ScopedInstance (Fin n) D,Q.maxDomainSize<P.toScoped.maxDomainSize →
      (∀ y,IsSubuniverse w (Q.domains y : Set D)) →
      (∀ C∈Q.constraints,IsSubuniverse (powerOperation w) (C.table : Set (C.scope→D))) →
      (solve Q=true ↔ Q.Solutions.Nonempty)) :
    P.solvePinnedNonlinkedFromRoot B G x solve=true ↔
      (P.restrictedSolutions (fun y => {a | a.val∈G y})).Nonempty := by
  classical
  by_cases hGne : ∀ y,(G y).Nonempty
  · rw [System.solvePinnedNonlinkedFromRoot,if_pos hGne]
    simp only [List.any_eq_true,Finset.mem_toList]
    rw [P.pinned_satisfiable_iff_exists_nonlinked_input G hG hGne hpaths hx]
    have hcorrect (c : (B.domains x : Set D)) := hIH (P.pinnedNonlinkedInput G x c)
      (P.pinnedNonlinkedInput_maxDomainSize_lt G hcycle hpaths hx hab c)
      (P.pinnedNonlinkedInput_domains_closed B hP hr hcycle hw G hGclosed x c)
      (P.pinnedNonlinkedInput_tables_closed B hP G x c)
    constructor
    · rintro ⟨c,_,hc⟩
      exact ⟨c,(hcorrect c).mp hc⟩
    · rintro ⟨c,hc⟩
      exact ⟨c,Finset.mem_attach _ c,(hcorrect c).mpr hc⟩
  · rw [System.solvePinnedNonlinkedFromRoot,if_neg hGne]
    constructor
    · intro h; cases h
    · rintro ⟨a,_,ha⟩
      exact False.elim (hGne (fun y => ⟨(a y).val,ha y⟩))

end ImpDichotomy.CSP.Heterogeneous
