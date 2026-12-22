import ImpDichotomy.CSP.NumberedCoverIrreducibility
import ImpDichotomy.CSP.DirectScopedNativePaths

/-!
# Irreducibility on the literal variables of an expanded cover

Construct the actual original projected witness directly on the cover's
finite variable type. Original irreducibility pulls back through literal
parent projections; original path-cycle consistency glues equal-parent
copies. No renumbering equivalence or irreducibility transport premise is
required, so this applies to the changing sum types in the cover trace.
-/

namespace ImpDichotomy.CSP.ScopedInstance.ReductionStrategy

open Algebra AlgebraicReductions Heterogeneous

variable {n : ℕ} {D : Type} [Fintype D] [DecidableEq D] {r : ℕ}
    {w : (Fin r → D) → D} {P : ScopedInstance (Fin n) D}

theorem direct_projected_cover (S : ReductionStrategy P w)
    (C : NormalizedExpandedCover (P.domainSystem (S.stages 0)) (P.domainOperations (S.stages 0)))
    (U : ScopedInstance C.Variables D)
    (hproj : U.IsProjectedSubinstance C.system.toScoped) :
    ExpandedCovering (P.domainSystem (S.stages 0))
      (fun y : U.vars => C.parent y.val)
      (U.domainSystem ((S.stages 0).copy (fun y => (C.parent y).val))) := by
  let A := (S.stages 0).copy (fun y => (C.parent y).val)
  have hphysical := C.system.direct_toScoped_domainSystem_cover A
  have hprojected := U.projected_domainSystem_cover C.system.toScoped hproj A rfl
  exact C.covering.trans (hphysical.trans hprojected)

theorem direct_projected_parent_diagonal (S : ReductionStrategy P w) (hcycle : P.IsCycleConsistent)
    (C : NormalizedExpandedCover (P.domainSystem (S.stages 0)) (P.domainOperations (S.stages 0)))
    (U : ScopedInstance C.Variables D)
    (hproj : U.IsProjectedSubinstance C.system.toScoped)
    {y y' : U.vars}
    (path : Heterogeneous.ConstraintPath
      (U.domainSystem ((S.stages 0).copy (fun z => (C.parent z).val))) y y')
    (e : C.parent y.val = C.parent y'.val)
    (a : ((S.stages 0).domains (C.parent y.val).val : Set D)) :
    path.Supports a (castValue (A := fun x : P.vars => ((S.stages 0).domains x.val : Set D)) e a) := by
  classical
  letI (x : P.vars) : Nonempty ((S.stages 0).domains x.val : Set D) :=
    ⟨⟨Classical.choose (S.nonempty 0 x.val x.property),
      Classical.choose_spec (S.nonempty 0 x.val x.property)⟩⟩
  have hinitial : P.withDomains (S.stages 0).domains = P := by rw [S.initial]; rfl
  have hbase := P.domainSystem_pathCycle (S.stages 0) (hinitial.symm ▸ hcycle)
  exact (S.direct_projected_cover C U hproj).path_supports_parent_diagonal
    (P.domainSystem_scope_injective (S.stages 0)) hbase path e a


theorem direct_projected_valueConnected_of_same_parent
    (S : ReductionStrategy P w) (hcycle : P.IsCycleConsistent)
    (C : NormalizedExpandedCover (P.domainSystem (S.stages 0)) (P.domainOperations (S.stages 0)))
    (U : ScopedInstance C.Variables D)
    (hproj : U.IsProjectedSubinstance C.system.toScoped)
    {y y' : U.vars}
    (path : Heterogeneous.ConstraintPath
      (U.domainSystem ((S.stages 0).copy (fun z => (C.parent z).val))) y y')
    (e : C.parent y.val = C.parent y'.val)
    (a : D) (ha : a ∈ U.domains y.val) : U.ValueConnected (y.val, a) (y'.val, a) := by
  let A := (S.stages 0).copy (fun z => (C.parent z).val)
  have hdom : ∀ z ∈ U.vars, A.domains z = U.domains z := fun z hz => (hproj.2.1 z hz).symm
  let a' : (A.domains y.val : Set D) := ⟨a, (hdom y.val y.property).symm ▸ ha⟩
  let b' : (A.domains y'.val : Set D) :=
    castValue (A := fun x : P.vars => ((S.stages 0).domains x.val : Set D)) e a'
  have hsup : path.Supports a' b' := S.direct_projected_parent_diagonal hcycle C U hproj path e a'
  have hlink := U.direct_native_linkedPairs_valueConnected A (a := a') (b := b') ⟨path, hsup⟩
  change (U.withDomains A.domains).ValueConnected (y.val, a) (y'.val, b'.val) at hlink
  have hval : (castValue (A := fun x : P.vars => ((S.stages 0).domains x.val : Set D)) e a').val = a :=
    castValue_subtype_val (A := fun x : P.vars => (S.stages 0).domains x.val) e a'
  change b'.val = a at hval
  rw [hval] at hlink
  exact (U.direct_withDomains_valueConnected_iff A.domains hdom _ _).mp hlink


theorem direct_projected_same_parent_gluing
    (S : ReductionStrategy P w) (hcycle : P.IsCycleConsistent)
    (C : NormalizedExpandedCover (P.domainSystem (S.stages 0)) (P.domainOperations (S.stages 0)))
    (U : ScopedInstance C.Variables D)
    (hproj : U.IsProjectedSubinstance C.system.toScoped) (hnf : ¬U.IsFragmented)
    {y y' : U.vars} (hy : U.Occurs y.val) (hy' : U.Occurs y'.val)
    (e : C.parent y.val = C.parent y'.val)
    (a : D) (ha : a ∈ U.domains y.val) : U.ValueConnected (y.val, a) (y'.val, a) := by
  obtain ⟨path⟩ := U.native_path_of_not_fragmented
    ((S.stages 0).copy (fun z => (C.parent z).val)) hnf hy hy'
  exact S.direct_projected_valueConnected_of_same_parent hcycle C U hproj path e a ha


noncomputable def directProjectedOriginalWitness (S : ReductionStrategy P w)
    (C : NormalizedExpandedCover (P.domainSystem (S.stages 0)) (P.domainOperations (S.stages 0)))
    (U : ScopedInstance C.Variables D) : ScopedInstance (Fin n) D :=
  P.parentProjectedInstance U (S.stages 0) (fun y => (C.parent y).val)
    (fun y _ => (C.parent y).property)

theorem directProjectedOriginalWitness_isProjected (S : ReductionStrategy P w)
    (C : NormalizedExpandedCover (P.domainSystem (S.stages 0)) (P.domainOperations (S.stages 0)))
    (U : ScopedInstance C.Variables D) :
    (S.directProjectedOriginalWitness C U).IsProjectedSubinstance P :=
  P.parentProjectedInstance_isProjected U (S.stages 0) (fun y => (C.parent y).val)
    (fun y _ => (C.parent y).property)

theorem direct_projected_linked_of_occurring
    (S : ReductionStrategy P w) (hcycle : P.IsCycleConsistent)
    (C : NormalizedExpandedCover (P.domainSystem (S.stages 0)) (P.domainOperations (S.stages 0)))
    (U : ScopedInstance C.Variables D)
    (hproj : U.IsProjectedSubinstance C.system.toScoped) (hnf : ¬U.IsFragmented)
    (hlinked : (S.directProjectedOriginalWitness C U).IsLinked)
    (hocc : ∃ x, (S.directProjectedOriginalWitness C U).Occurs x) : U.IsLinked := by
  classical
  let parent := fun y => (C.parent y).val
  have hparent : ∀ y ∈ U.vars, parent y ∈ P.vars := fun y _ => (C.parent y).property
  have hne : ∀ x : P.vars, ((S.stages 0).domains x.val).Nonempty :=
    fun x => S.nonempty 0 x.val x.property
  have hdomains : ∀ y ∈ U.vars, U.domains y = (S.stages 0).domains (parent y) := hproj.2.1
  let A := (S.stages 0).copy parent
  have hdom : ∀ y ∈ U.vars, A.domains y = U.domains y := fun y hy => (hdomains y hy).symm
  have hcover : ExpandedCovering (P.domainSystem (S.stages 0)) (U.parentOnVars P parent hparent)
      (U.domainSystem A) := S.direct_projected_cover C U hproj
  letI (x : P.vars) : Nonempty ((S.stages 0).domains x.val : Set D) :=
    ⟨⟨Classical.choose (hne x), Classical.choose_spec (hne x)⟩⟩
  have hinitial : P.withDomains (S.stages 0).domains = P := by rw [S.initial]; rfl
  have hbase := P.domainSystem_pathCycle (S.stages 0) (hinitial.symm ▸ hcycle)
  have hnativeCycle := hcover.path_cycle (P.domainSystem_scope_injective (S.stages 0)) hbase
  have hglue : ∀ u v : U.vars, U.Occurs u.val → U.Occurs v.val → parent u.val = parent v.val →
      ∀ a ∈ U.domains u.val, U.ValueConnected (u.val, a) (v.val, a) := by
    intro u v hu hv heq a ha
    exact S.direct_projected_same_parent_gluing hcycle C U hproj hnf hu hv (Subtype.ext heq) a ha
  obtain ⟨x, hx⟩ := hocc
  obtain ⟨u, hu, hux⟩ := P.parentProjectedInstance_occurs_parent U (S.stages 0) parent hparent hx
  have huVars : u ∈ U.vars := by obtain ⟨c, hc, huc⟩ := hu; exact U.scopes_subset c hc huc
  let u' : U.vars := ⟨u, huVars⟩
  apply U.direct_linked_of_one_occurring_universal A hdom hnf hnativeCycle u' hu
  intro a ha b hb
  have haR : a ∈ (S.directProjectedOriginalWitness C U).domains x := by
    change a ∈ P.domains x
    rw [← hux, ← S.initial, ← hdomains u huVars]
    exact ha
  have hbR : b ∈ (S.directProjectedOriginalWitness C U).domains x := by
    change b ∈ P.domains x
    rw [← hux, ← S.initial, ← hdomains u huVars]
    exact hb
  exact P.parentProjectedInstance_lift_valueConnected U (S.stages 0) S.initial parent hparent hne hdomains hglue
    (hlinked x hx a haR b hbR) u' u' hu hu hux hux ha


theorem directCoverStrategy_irreducible
    (S : ReductionStrategy P w) (hcycle : P.IsCycleConsistent) (hirr : P.IsIrreducible)
    (C : NormalizedExpandedCover (P.domainSystem (S.stages 0)) (P.domainOperations (S.stages 0))) :
    C.system.toScoped.IsIrreducible := by
  intro U hproj
  by_cases hfragmented : U.IsFragmented
  · exact Or.inl hfragmented
  let parent := fun y => (C.parent y).val
  have hparent : ∀ y ∈ U.vars, parent y ∈ P.vars := fun y _ => (C.parent y).property
  have hne : ∀ x : P.vars, ((S.stages 0).domains x.val).Nonempty :=
    fun x => S.nonempty 0 x.val x.property
  have hneP : P.NonemptyDomains := by
    intro x hx
    have h := S.nonempty 0 x hx
    rwa [S.initial] at h
  have hdomains : ∀ y ∈ U.vars, U.domains y = (S.stages 0).domains (parent y) := hproj.2.1
  have hcover : ExpandedCovering (P.domainSystem (S.stages 0)) (U.parentOnVars P parent hparent)
      (U.domainSystem ((S.stages 0).copy parent)) := S.direct_projected_cover C U hproj
  have hRproj := S.directProjectedOriginalWitness_isProjected C U
  have hpull : (S.directProjectedOriginalWitness C U).HasSubdirectSolutions → U.HasSubdirectSolutions := by
    intro hsub
    exact P.parentProjectedInstance_subdirect_pullback U (S.stages 0) S.initial parent hparent
      hcover hne hdomains hsub
  rcases hirr _ hRproj with hRfrag | hRlinked | hRsub
  · exact (hfragmented (P.parentProjectedInstance_fragmented_pullback U (S.stages 0)
      parent hparent hcover hRfrag)).elim
  · by_cases hocc : ∃ x, (S.directProjectedOriginalWitness C U).Occurs x
    · exact Or.inr (Or.inl (S.direct_projected_linked_of_occurring hcycle C U hproj hfragmented hRlinked hocc))
    · have hno : ∀ x ∈ (S.directProjectedOriginalWitness C U).vars, ¬(S.directProjectedOriginalWitness C U).Occurs x :=
        fun x _ hx => hocc ⟨x, hx⟩
      have hsub := (S.directProjectedOriginalWitness C U).hasSubdirectSolutions_of_no_occurs hno
        (hRproj.nonemptyDomains hneP) (hRproj.tables_nonempty hcycle.oneConsistent hneP S.nullary)
      exact Or.inr (Or.inr (hpull hsub))
  · exact Or.inr (Or.inr (hpull hRsub))


end ImpDichotomy.CSP.ScopedInstance.ReductionStrategy
