import ImpDichotomy.Complexity.MachineNonlinkedSearch
import ImpDichotomy.Complexity.MachineLinearFibreCalls
import ImpDichotomy.CSP.ComputedNonlinkedSolver

/-! # Actual pinned nonlinked search uses only strictly smaller closed CSP calls -/

namespace ImpDichotomy.Complexity.NonlinkedSearchMachine

open Algebra Algorithm

variable {D : Type} [Fintype D] [DecidableEq D] {n R r : ℕ} {w : (Fin r→D)→D}

theorem pinsNonempty_represents (P : CSP.ScopedInstance (Fin n) D)
    (raw : ScopedInstanceMachine.Data (D := D)) (hraw : ScopedInstanceMachine.Represents P raw)
    (G : CSP.Domains (Fin n) D) : pinsNonempty (raw,List.ofFn G)=true ↔
      ∀x∈P.vars,(G x).Nonempty := by
  simp only [pinsNonempty,Bool.not_eq_true',ScopedFeasibilityMachine.hasEmpty,hraw.1,
    ScopedTableMachine.scopeData,List.any_map,Function.comp_def,ScopedFeasibilityMachine.emptyAt,
    DomainTableMachine.lookup_ofFn,List.any_eq_false,decide_eq_true_eq]
  constructor
  · intro h x hx
    exact Finset.nonempty_iff_ne_empty.mpr (h ⟨x,hx⟩ (finiteScopeEnumeration_complete _ _))
  · intro h x _
    exact Finset.nonempty_iff_ne_empty.mp (h x.val x.property)

theorem rawComputedPinnedInput_represents (P : CSP.ScopedInstance (Fin n) D) (hP : P.IsOneConsistent)
    (raw : ScopedInstanceMachine.Data (D := D)) (hraw : ScopedInstanceMachine.Represents P raw)
    (root : Fin n) (c : D) (hc : c∈P.domains root) (G : CSP.Domains (Fin n) D) :
    ScopedInstanceMachine.Represents (P.rawComputedPinnedInput G root c)
      (LinkedComponentMachine.pinnedQuery ((raw,(root.val,c)),List.ofFn G)) := by
  simpa only [CSP.ScopedInstance.rawComputedPinnedInput,P.computedComponentDomains_eq_reachableSets] using
    LinkedComponentMachine.pinnedQuery_represents P hP raw hraw root c hc G

theorem search_correct_from_root (P : CSP.ScopedInstance (Fin n) D) (hcard : P.BoundedArity R)
    (hclosed : ∀x,IsSubuniverse w (P.domains x : Set D))
    (htables : ∀C∈P.constraints,IsSubuniverse (powerOperation w) (C.table : Set (C.scope→D)))
    (hr : 0<r) (hw : IsIdempotent w) (hcycle : P.IsCycleConsistent) (hnf : ¬P.IsFragmented)
    (raw : ScopedInstanceMachine.Data (D := D)) (hraw : ScopedInstanceMachine.Represents P raw)
    (G : CSP.Domains (Fin n) D) (hG : ∀x∈P.vars,G x⊆P.domains x)
    (hGclosed : ∀x∈P.vars,IsSubuniverse w (G x : Set D))
    {root : Fin n} (hroot : P.Occurs root) {a b : D} (ha : a∈P.domains root) (hb : b∈P.domains root)
    (hab : ¬P.ValueConnected (root,a) (root,b))
    (solve : ScopedInstanceMachine.Data (D := D)→Bool) (hIH : LinearFibreCallMachine.SmallerCorrect P w R solve) :
    search solve (root.val,(raw,List.ofFn G))=true ↔ (P.withDomains G).Solutions.Nonempty := by
  have hQ (c : D) (hc : c∈P.domains root) :
      solve (LinkedComponentMachine.pinnedQuery ((raw,(root.val,c)),List.ofFn G))=true ↔
        (P.rawComputedPinnedInput G root c).Solutions.Nonempty :=
    hIH _ _ (P.rawComputedPinnedInput_maxDomainSize_lt G hcycle hnf hroot ha hb hab hc) hcard
      (P.rawComputedPinnedInput_domains_closed hclosed htables hr hcycle hw G hGclosed hroot hc)
      (P.rawComputedPinnedInput_tables_closed htables G root c)
      (rawComputedPinnedInput_represents P hcycle.oneConsistent raw hraw root c hc G)
  rw [search_spec,pinsNonempty_represents P raw hraw G]
  have hdom : NonlinkedRootMachine.domainAt (root.val,raw)=P.domains root := by
    simp only [NonlinkedRootMachine.domainAt,hraw.2.1,DomainTableMachine.lookup_ofFn]
  rw [hdom]
  constructor
  · rintro ⟨hGne,c,hc,htrue⟩
    exact (P.pinned_satisfiable_iff_exists_rawComputedInput G hG hGne hnf hroot).mpr ⟨c,hc,(hQ c hc).mp htrue⟩
  · intro hsat
    have hGne : ∀x∈P.vars,(G x).Nonempty := by
      obtain ⟨φ,hφ⟩ := hsat
      intro x hx
      exact ⟨φ ⟨x,hx⟩,hφ.1 ⟨x,hx⟩⟩
    obtain ⟨c,hc,hquery⟩ := (P.pinned_satisfiable_iff_exists_rawComputedInput G hG hGne hnf hroot).mp hsat
    exact ⟨hGne,c,hc,(hQ c hc).mpr hquery⟩

theorem run_correct_of_not_linked (P : CSP.ScopedInstance (Fin n) D) (hcard : P.BoundedArity R)
    (hclosed : ∀x,IsSubuniverse w (P.domains x : Set D))
    (htables : ∀C∈P.constraints,IsSubuniverse (powerOperation w) (C.table : Set (C.scope→D)))
    (hr : 0<r) (hw : IsIdempotent w) (hcycle : P.IsCycleConsistent) (hnf : ¬P.IsFragmented)
    (hnl : ¬P.IsLinked)
    (raw : ScopedInstanceMachine.Data (D := D)) (hraw : ScopedInstanceMachine.Represents P raw)
    (G : CSP.Domains (Fin n) D) (hG : ∀x∈P.vars,G x⊆P.domains x)
    (hGclosed : ∀x∈P.vars,IsSubuniverse w (G x : Set D))
    (solve : ScopedInstanceMachine.Data (D := D)→Bool) (hIH : LinearFibreCallMachine.SmallerCorrect P w R solve) :
    (run solve (raw,List.ofFn G)).1=true ∧
      ((run solve (raw,List.ofFn G)).2=true ↔ (P.withDomains G).Solutions.Nonempty) := by
  have hflag : (NonlinkedRootMachine.select raw).1=true := by
    cases h : (NonlinkedRootMachine.select raw).1
    · exact False.elim (hnl ((NonlinkedRootMachine.select_false_iff_linked P hcycle.oneConsistent raw hraw).mp h))
    · rfl
  obtain ⟨root,hroot,hname,a,ha,b,hb,hab⟩ :=
    NonlinkedRootMachine.select_true_spec P hcycle.oneConsistent raw hraw hflag
  refine ⟨hflag,?_⟩
  simpa only [run,hflag,if_true,hname] using
    search_correct_from_root P hcard hclosed htables hr hw hcycle hnf raw hraw G hG hGclosed
      hroot ha hb hab solve hIH

end ImpDichotomy.Complexity.NonlinkedSearchMachine
