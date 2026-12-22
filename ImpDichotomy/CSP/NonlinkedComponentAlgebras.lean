import ImpDichotomy.CSP.SolveNonlinkedComponents

/-! # Actual algebra and support invariants of the smaller nonlinked queries -/

namespace ImpDichotomy.CSP.Heterogeneous

open Algebra Relations ScopedInstance

variable {D : Type} [Fintype D] [DecidableEq D] {n m r : ℕ} {w : (Fin r→D)→D}
    (B : ClosedDomains (X := Fin n) w)
    (P : System (Fin n) (fun x => (B.domains x : Set D)) m)

theorem System.nonlinkedComponentInput_domains_closed
    (hP : P.PreservedBy (fun x => B.operation x)) (hr : 0<r)
    (hcycle : P.IsPathCycleConsistent) (hw : IsIdempotent w)
    (x : Fin n) (c : (B.domains x : Set D)) :
    ∀ y,IsSubuniverse w ((P.nonlinkedComponentInput x c).domains y : Set D) :=
  (P.activeLinkedClosedDomains B hP hr hcycle hw x c).closed

theorem System.nonlinkedComponentInput_tables_closed
    (hP : P.PreservedBy (fun x => B.operation x)) (x : Fin n) (c : (B.domains x : Set D)) :
    ∀ C∈(P.nonlinkedComponentInput x c).constraints,
      IsSubuniverse (powerOperation w) (C.table : Set (C.scope→D)) :=
  P.toScoped_constraints_closed B.closed hP

theorem System.nonlinkedComponentInput_oneConsistent
    (hcycle : P.IsPathCycleConsistent) (x : Fin n) (c : (B.domains x : Set D)) :
    (P.nonlinkedComponentInput x c).IsOneConsistent := by
  have hone := (System.oneConsistentOn_univ_of_pathCycle hcycle).inter_activeLinkedDomain x c
  apply P.toScoped_withDomains_oneConsistent (P.activeLinkedFiniteDomains x c)
    (P.activeLinkedFiniteDomains_subset x c)
  intro j i a ha
  have hac : a∈Set.univ ∩ P.activeLinkedDomain x c ((P.constraint j).scope i) :=
    ⟨Set.mem_univ _,(P.mem_activeLinkedFiniteDomains_iff x c _ a).mp ha⟩
  obtain ⟨t,ht,hcoh,htD,hti⟩ := hone j i a hac
  exact ⟨t,ht,hcoh,fun q => (P.mem_activeLinkedFiniteDomains_iff x c _ (t q)).mpr (htD q).2,hti⟩

end ImpDichotomy.CSP.Heterogeneous
