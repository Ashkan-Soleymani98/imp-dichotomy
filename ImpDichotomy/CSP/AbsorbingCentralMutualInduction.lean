import ImpDichotomy.CSP.NumberedCrucialDescendants
import ImpDichotomy.CSP.LinkedConnectedSelections

/-! # Full absorbing/central source 9.7 induction step

Starting from the literal original restriction, every countermodel
refinement, normalization, numbering, copied minimality, profile bound,
and linked connected descendant is constructed. The final contradiction
uses the actual prime replacement theorem. Only the precisely stated
smaller-9.7, smaller-final-9.8, and earlier-at-rank-9.6 induction
hypotheses remain; none is asserted as an external result here.
-/

namespace ImpDichotomy.CSP.ScopedInstance

open Algebra AlgebraicReductions Heterogeneous

variable {n r : ℕ} {D : Type} [Fintype D] [DecidableEq D] {w : (Fin r → D) → D}

theorem HasReductionType.solution_of_absorbing_or_central_mutual_IH
    {P : ScopedInstance (Fin n) D} {kind : ReductionKind} {A B : ClosedDomains (X := Fin n) w}
    (hred : HasReductionType P kind A B) (hkind : kind=.absorbing ∨ kind=.central)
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
  have hnonlinear : kind≠.linear := by rcases hkind with rfl | rfl <;> decide
  obtain ⟨T,hTB,hmin,honeT,hneT,hzeroT,hproper,_⟩ :=
    hred.exists_minimal_unsat_refinement hnonlinear hA hw hr htables hcycle hsat hone hne hzero
  obtain ⟨C,honto,hcr⟩ := exists_normalized_crucial_cover_of_unsat hmin.1.1 htables hneT hzeroT
  obtain ⟨R⟩ := C.exists_linked_descendant_of_copied_minimal honto hnonlinear hmin hproper
    hA hw hr hcycle hirr hsat hneT honeT hcr _ le_rfl h97 h98 h96
  letI : ∀ j,DecidableEq (R.system.constraint j).Index := R.index_decidableEq
  obtain ⟨a,ha⟩ := C.numbered_ambient_solution hA hsat
  letI : ∀ y : Fin (Fintype.card C.Variables),Nonempty (A.domains (C.numberedParent y).val : Set D) :=
    fun y => ⟨a y⟩
  have hpathC := (C.numbered_cycle_irreducible hA hcycle hirr hsat).1
  have hinjC : ∀ j,Function.Injective (C.numberedSystem.constraint j).scope :=
    C.system.renameVariables_scope_injective C.variableNumbering C.normalized.scope_injective
  have hpathR : R.system.IsPathCycleConsistent := R.covering.path_cycle hinjC hpathC
  have hsatR : R.system.Solutions.Nonempty := ⟨fun y => a (R.parent y),R.covering.solution_pullback ha⟩
  have hrelativeNe : ∀ y,((C.numberedCopiedDomains A).relative (C.numberedCopiedDomains T) (R.parent y)).Nonempty := by
    intro y
    obtain ⟨b,hb⟩ := C.numbered_copied_nonempty hneT (R.parent y)
    exact ⟨⟨b,(C.numbered_copied_minimal hmin).1.1 _ hb⟩,hb⟩
  have hfamily := (C.numbered_copied_minimal hmin).1.coordinate_family R.parent
    (fun _ => Finset.mem_univ _)
  exact R.crucial.false_of_linkedConnectedSelection_absorbing_or_central hrelativeNe R.compatible
    R.scope_injective
    (fun y => restrictedOperation_isSpecialWeakNearUnanimity
      (A.closed (C.numberedParent (R.parent y)).val) hw)
    hr hpathR R.selection hsatR hkind hfamily

end ImpDichotomy.CSP.ScopedInstance
