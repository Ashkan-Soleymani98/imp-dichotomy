import ImpDichotomy.CSP.AbsorbingCentralMutualInduction
import ImpDichotomy.CSP.CoverCounterexampleReflection
import ImpDichotomy.CSP.FiniteLinkedPCContradiction

/-! # Full PC source 9.7 induction step with the attained finite family

The actual minimal-PC family is finite. A globally minimum positive
unsatisfied count is attained by an actual surjective normalized cover.
One surviving member is chosen; every normalization, numbering, copied
minimality and strict smaller-IH use is checked. Global count minimality
retains simultaneous cruciality in the actual linked connected
descendant, so the checked PC quotient/prime contradiction applies.
Only the exact source mutual induction hypotheses remain explicit.
-/

namespace ImpDichotomy.CSP.ScopedInstance

open Algebra AlgebraicReductions Heterogeneous

variable {n r : ℕ} {D : Type} [Fintype D] [DecidableEq D] {w : (Fin r → D) → D}

theorem HasReductionType.solution_of_pc_mutual_IH
    {P : ScopedInstance (Fin n) D} {A B : ClosedDomains (X := Fin n) w}
    (hred : HasReductionType P .pc A B)
    (hA : A.domains=P.domains) (hw : IsSpecialWeakNearUnanimity w) (hr : 2≤r)
    (htables : ∀ c∈P.constraints,IsSubuniverse (powerOperation w) (c.table : Set (c.scope → D)))
    (hcycle : P.IsCycleConsistent) (hirr : P.IsIrreducible) (hsat : P.Solutions.Nonempty)
    (hone : (P.withDomains B.domains).IsOneConsistent) (hne : (P.withDomains B.domains).NonemptyDomains)
    (h97 : SmallerNonlinearIH w (DomainProfile.domainRank P.vars A.domains))
    (h98 : SmallerOneStepCriticalityIH w (DomainProfile.domainRank P.vars A.domains))
    (h96 : EarlierConnectedCoverIH w (DomainProfile.domainRank P.vars A.domains)) :
    (P.withDomains B.domains).Solutions.Nonempty := by
  classical
  by_contra hnot
  have hzero := Set.not_nonempty_iff_eq_empty.mp hnot
  obtain ⟨T,_,hmin,honeT,hneT,hzeroT,_,_⟩ := hred.exists_minimal_unsat_refinement
    (by decide) hA hw hr htables hcycle hsat hone hne hzero
  let seed₀ : MinimalPCReductionIndex P A := ⟨T,hmin,honeT,hneT⟩
  obtain ⟨C,honto,hpos,hcountMin,hall⟩ := P.exists_surjective_simultaneous_minimalPC_cover A
    htables ⟨seed₀,hzeroT⟩
  obtain ⟨seed,hseed⟩ := Finset.card_pos.mp hpos
  have hzeroC := (C.toFinite.mem_unsatIndices (P.minimalPCDomains A) seed).mp hseed
  have hcrC := hall seed hzeroC
  have hproper := proper_of_sat_and_unsat_restriction hA hsat
    (original_unsat_of_restricted_cover_unsat C.toFinite seed.property.1.1.1 hzeroC)
  obtain ⟨R⟩ := C.exists_linked_descendant_of_copied_minimal honto (by decide) seed.property.1 hproper
    hA hw hr hcycle hirr hsat seed.property.2.2 seed.property.2.1 hcrC _ le_rfl h97 h98 h96
  let E := C.numberedAsFinite.comp R.toFiniteExpandedCover
  letI : ∀ j,DecidableEq (R.system.constraint j).Index := R.index_decidableEq
  have hallE : ∀ i,E.system.restrictedSolutions (fun y => P.minimalPCDomains A i (E.parent y))=∅ →
      E.system.IsCrucial (fun y => P.domainOperations A (E.parent y))
        (fun y => P.minimalPCDomains A i (E.parent y)) :=
    C.numbered_descendant_crucial_all_unsat (P.minimalPCDomains A) hcountMin R.toFiniteExpandedCover
      R.scope_injective seed R.crucial
  let selected : Fin R.count := Classical.choice R.crucial.nonempty
  have hzeroE : E.system.restrictedSolutions (fun y => P.minimalPCDomains A seed (E.parent y))=∅ :=
    (R.crucial.constraint selected).unsatisfiable
  obtain ⟨a,ha⟩ := C.numbered_ambient_solution hA hsat
  letI : ∀ y : Fin (Fintype.card C.Variables),Nonempty (A.domains (C.numberedParent y).val : Set D) :=
    fun y => ⟨a y⟩
  have hpathC := (C.numbered_cycle_irreducible hA hcycle hirr hsat).1
  have hinjC : ∀ j,Function.Injective (C.numberedSystem.constraint j).scope :=
    C.system.renameVariables_scope_injective C.variableNumbering C.normalized.scope_injective
  have hpathE : E.system.IsPathCycleConsistent := R.covering.path_cycle hinjC hpathC
  have hsatE : E.system.Solutions.Nonempty := ⟨fun y => a (R.parent y),R.covering.solution_pullback ha⟩
  obtain ⟨φ,hφ⟩ := hsat
  have hneP : P.NonemptyDomains := fun x hx => ⟨φ ⟨x,hx⟩,hφ.1 _⟩
  let S := P.initialStrategy A hA hcycle.oneConsistent hneP (nullaryFeasible_of_solution hφ)
  have hno : ∀ y∈P.vars,NoProperBinaryAbsorber (A.operation y) ∧ NoProperCenter (A.operation y) :=
    fun y hy => ⟨(hred.2 y hy).1,(hred.2 y hy).2.1⟩
  exact S.false_of_finite_linked_selection_minimalPC hw hr htables hcycle hno seed E R.scope_injective
    hallE hzeroE hpathE R.selection hsatE

/-- The complete source-9.7 induction step. The simultaneous induction must
still discharge precisely the three explicit IH arguments. -/
theorem HasReductionType.solution_of_nonlinear_mutual_IH
    {P : ScopedInstance (Fin n) D} {kind : ReductionKind} {A B : ClosedDomains (X := Fin n) w}
    (hred : HasReductionType P kind A B) (hkind : kind≠.linear)
    (hA : A.domains=P.domains) (hw : IsSpecialWeakNearUnanimity w) (hr : 2≤r)
    (htables : ∀ c∈P.constraints,IsSubuniverse (powerOperation w) (c.table : Set (c.scope → D)))
    (hcycle : P.IsCycleConsistent) (hirr : P.IsIrreducible) (hsat : P.Solutions.Nonempty)
    (hone : (P.withDomains B.domains).IsOneConsistent) (hne : (P.withDomains B.domains).NonemptyDomains)
    (h97 : SmallerNonlinearIH w (DomainProfile.domainRank P.vars A.domains))
    (h98 : SmallerOneStepCriticalityIH w (DomainProfile.domainRank P.vars A.domains))
    (h96 : EarlierConnectedCoverIH w (DomainProfile.domainRank P.vars A.domains)) :
    (P.withDomains B.domains).Solutions.Nonempty := by
  cases kind with
  | absorbing =>
    exact hred.solution_of_absorbing_or_central_mutual_IH (Or.inl rfl)
      hA hw hr htables hcycle hirr hsat hone hne h97 h98 h96
  | central =>
    exact hred.solution_of_absorbing_or_central_mutual_IH (Or.inr rfl)
      hA hw hr htables hcycle hirr hsat hone hne h97 h98 h96
  | pc => exact hred.solution_of_pc_mutual_IH hA hw hr htables hcycle hirr hsat hone hne h97 h98 h96
  | linear => exact (hkind rfl).elim

end ImpDichotomy.CSP.ScopedInstance
