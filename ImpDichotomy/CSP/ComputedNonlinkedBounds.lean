import ImpDichotomy.CSP.ComputedNonlinkedDomains
import ImpDichotomy.CSP.ScopedVariablePaths
import ImpDichotomy.CSP.IrreducibilityBounds
import ImpDichotomy.CSP.ConstraintPathRelations

/-!
# Strict maximum-domain and profile bounds for raw computed components

Original cycle consistency transports properness from the selected root
to every occurring variable. The actual recursive instance prunes unused
declarations, so every remaining domain shrinks, even after arbitrary pins.
-/

namespace ImpDichotomy.CSP.ScopedInstance

variable {D : Type} [Fintype D] [DecidableEq D] {n : ℕ}

theorem computedComponentDomains_proper_at_root (P : ScopedInstance (Fin n) D) (root : Fin n)
    {a b c : D} (ha : a∈P.domains root) (hb : b∈P.domains root)
    (hab : ¬P.ValueConnected (root,a) (root,b)) :
    P.computedComponentDomains root c root≠P.domains root := by
  intro hfull
  have hca := (P.mem_computedComponentDomains root root c a).mp (hfull.symm ▸ ha)
  have hcb := (P.mem_computedComponentDomains root root c b).mp (hfull.symm ▸ hb)
  exact hab ((P.valueConnected_symm hca).trans hcb)

theorem computedComponentDomains_proper_of_path (P : ScopedInstance (Fin n) D)
    (hcycle : P.IsCycleConsistent) {root y : P.vars}
    (path : ConstraintPath P.codedInstance root y) {c : D} (hc : c∈P.domains root.val)
    (hroot : P.computedComponentDomains root.val c root.val≠P.domains root.val) :
    P.computedComponentDomains root.val c y.val≠P.domains y.val := by
  intro hfull
  apply hroot
  apply Finset.Subset.antisymm (P.computedComponentDomains_subset root.val hc root.val)
  intro b hb
  have hcyclePath := hcycle.2 root b hb (path.append path.reverse)
  obtain ⟨d,hbd,_⟩ := (path.supports_append_iff path.reverse b b).mp hcyclePath
  have hd : d∈P.domains y.val := hbd.endpoints.2
  have hcd := (P.mem_computedComponentDomains root.val y.val c d).mp (hfull.symm ▸ hd)
  have hbd' := P.coded_pathSupports_valueConnected path hbd
  exact (P.mem_computedComponentDomains root.val root.val c b).mpr
    (hcd.trans (P.valueConnected_symm hbd'))

theorem computedComponentDomains_proper_of_occurs (P : ScopedInstance (Fin n) D)
    (hcycle : P.IsCycleConsistent) (hnf : ¬P.IsFragmented)
    {root : Fin n} (hroot : P.Occurs root) {a b c : D}
    (ha : a∈P.domains root) (hb : b∈P.domains root)
    (hab : ¬P.ValueConnected (root,a) (root,b)) (hc : c∈P.domains root)
    {y : Fin n} (hy : P.Occurs y) :
    P.computedComponentDomains root c y≠P.domains y := by
  have hrootVars : root∈P.vars := by
    obtain ⟨C,hC,hrootC⟩ := hroot
    exact P.scopes_subset C hC hrootC
  have hyVars : y∈P.vars := by
    obtain ⟨C,hC,hyC⟩ := hy
    exact P.scopes_subset C hC hyC
  obtain ⟨path⟩ := P.exists_variable_path_of_not_fragmented hnf
    ⟨root,hrootVars⟩ ⟨y,hyVars⟩ hroot hy
  exact P.computedComponentDomains_proper_of_path hcycle path hc
    (P.computedComponentDomains_proper_at_root root ha hb hab)

theorem rawComputedPinnedInput_maxDomainSize_lt (P : ScopedInstance (Fin n) D)
    (G : Fin n→Finset D) (hcycle : P.IsCycleConsistent) (hnf : ¬P.IsFragmented)
    {root : Fin n} (hroot : P.Occurs root) {a b c : D}
    (ha : a∈P.domains root) (hb : b∈P.domains root)
    (hab : ¬P.ValueConnected (root,a) (root,b)) (hc : c∈P.domains root) :
    (P.rawComputedPinnedInput G root c).maxDomainSize<P.maxDomainSize := by
  have hrootVars : root∈P.vars := by
    obtain ⟨C,hC,hrootC⟩ := hroot
    exact P.scopes_subset C hC hrootC
  have hmax : 0<P.maxDomainSize :=
    (Finset.card_pos.mpr ⟨c,hc⟩).trans_le (Finset.le_sup (f := fun y => (P.domains y).card) hrootVars)
  apply (Finset.sup_lt_iff hmax).mpr
  intro y hy
  have hyOcc := (P.mem_activeVariables y).mp hy
  have hproper := P.computedComponentDomains_proper_of_occurs hcycle hnf hroot ha hb hab hc hyOcc
  have hcard := Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
    ⟨P.computedComponentDomains_subset root hc y,hproper⟩)
  exact ((Finset.card_le_card Finset.inter_subset_left).trans_lt hcard).trans_le
    (Finset.le_sup (f := fun z => (P.domains z).card) (P.activeVariables_subset hy))

theorem rawComputedPinnedInput_domainRank_lt (P : ScopedInstance (Fin n) D)
    (G : Fin n→Finset D) (hcycle : P.IsCycleConsistent) (hnf : ¬P.IsFragmented)
    {root : Fin n} (hroot : P.Occurs root) {a b c : D}
    (ha : a∈P.domains root) (hb : b∈P.domains root)
    (hab : ¬P.ValueConnected (root,a) (root,b)) (hc : c∈P.domains root) :
    DomainProfile.domainRank (P.rawComputedPinnedInput G root c).vars
      (P.rawComputedPinnedInput G root c).domains<DomainProfile.domainRank P.vars P.domains := by
  apply P.domainRank_active_lt_of_all_occurring_proper P.domains
    (fun y => P.computedComponentDomains root c y∩G y)
    (fun y => Finset.inter_subset_left.trans (P.computedComponentDomains_subset root hc y)) ⟨root,hroot⟩
  intro y hy heq
  have hproper := P.computedComponentDomains_proper_of_occurs hcycle hnf hroot ha hb hab hc hy
  apply hproper
  exact Finset.Subset.antisymm (P.computedComponentDomains_subset root hc y)
    (heq ▸ Finset.inter_subset_left)

end ImpDichotomy.CSP.ScopedInstance
