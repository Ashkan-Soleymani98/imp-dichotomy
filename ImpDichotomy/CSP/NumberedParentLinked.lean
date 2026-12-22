import ImpDichotomy.CSP.ParentProjectedPaths
import ImpDichotomy.CSP.ParentProjectedOccurrences
import ImpDichotomy.CSP.NumberedParentGluing
import ImpDichotomy.CSP.ScopedLinkedPropagation

/-! # The actual linked original witness forces the numbered projected witness linked -/

namespace ImpDichotomy.CSP.ScopedInstance.ReductionStrategy

open Algebra AlgebraicReductions Heterogeneous

variable {n : ℕ} {D : Type} [Fintype D] [DecidableEq D] {r : ℕ}
    {w : (Fin r → D) → D} {P : ScopedInstance (Fin n) D}

noncomputable def projectedOriginalWitness (S : ReductionStrategy P w)
    (C : NormalizedExpandedCover (P.domainSystem (S.stages 0)) (P.domainOperations (S.stages 0)))
    (U : ScopedInstance (Fin (Fintype.card C.Variables)) D) : ScopedInstance (Fin n) D :=
  P.parentProjectedInstance U (S.stages 0) (fun y => (C.numberedParent y).val)
    (fun y _ => (C.numberedParent y).property)

theorem projectedOriginalWitness_isProjected (S : ReductionStrategy P w)
    (C : NormalizedExpandedCover (P.domainSystem (S.stages 0)) (P.domainOperations (S.stages 0)))
    (U : ScopedInstance (Fin (Fintype.card C.Variables)) D) :
    (S.projectedOriginalWitness C U).IsProjectedSubinstance P :=
  P.parentProjectedInstance_isProjected U (S.stages 0) (fun y => (C.numberedParent y).val)
    (fun y _ => (C.numberedParent y).property)

theorem numbered_projected_linked_of_occurring
    (S : ReductionStrategy P w) (hcycle : P.IsCycleConsistent)
    (C : NormalizedExpandedCover (P.domainSystem (S.stages 0)) (P.domainOperations (S.stages 0)))
    (U : ScopedInstance (Fin (Fintype.card C.Variables)) D)
    (hproj : U.IsProjectedSubinstance C.numberedSystem.toScoped) (hnf : ¬U.IsFragmented)
    (hlinked : (S.projectedOriginalWitness C U).IsLinked)
    (hocc : ∃ x, (S.projectedOriginalWitness C U).Occurs x) : U.IsLinked := by
  classical
  let parent := fun y => (C.numberedParent y).val
  have hparent : ∀ y ∈ U.vars, parent y ∈ P.vars := fun y _ => (C.numberedParent y).property
  have hne : ∀ x : P.vars, ((S.stages 0).domains x.val).Nonempty :=
    fun x => S.nonempty 0 x.val x.property
  have hdomains : ∀ y ∈ U.vars, U.domains y = (S.stages 0).domains (parent y) := hproj.2.1
  let A := (S.stages 0).copy parent
  have hdom : ∀ y ∈ U.vars, A.domains y = U.domains y := fun y hy => (hdomains y hy).symm
  have hcover : ExpandedCovering (P.domainSystem (S.stages 0)) (U.parentOnVars P parent hparent)
      (U.domainSystem A) := S.numbered_projected_cover C U hproj
  letI (x : P.vars) : Nonempty ((S.stages 0).domains x.val : Set D) :=
    ⟨⟨Classical.choose (hne x), Classical.choose_spec (hne x)⟩⟩
  have hinitial : P.withDomains (S.stages 0).domains = P := by rw [S.initial]; rfl
  have hbase := P.domainSystem_pathCycle (S.stages 0) (hinitial.symm ▸ hcycle)
  have hnativeCycle := hcover.path_cycle (P.domainSystem_scope_injective (S.stages 0)) hbase
  have hglue : ∀ u v : U.vars, U.Occurs u.val → U.Occurs v.val → parent u.val = parent v.val →
      ∀ a ∈ U.domains u.val, U.ValueConnected (u.val, a) (v.val, a) := by
    intro u v hu hv heq a ha
    exact S.numbered_projected_same_parent_gluing hcycle C U hproj hnf hu hv (Subtype.ext heq) a ha
  obtain ⟨x, hx⟩ := hocc
  obtain ⟨u, hu, hux⟩ := P.parentProjectedInstance_occurs_parent U (S.stages 0) parent hparent hx
  have huVars : u ∈ U.vars := by obtain ⟨c, hc, huc⟩ := hu; exact U.scopes_subset c hc huc
  let u' : U.vars := ⟨u, huVars⟩
  apply U.linked_of_one_occurring_universal A hdom hnf hnativeCycle u' hu
  intro a ha b hb
  have haR : a ∈ (S.projectedOriginalWitness C U).domains x := by
    change a ∈ P.domains x
    rw [← hux, ← S.initial, ← hdomains u huVars]
    exact ha
  have hbR : b ∈ (S.projectedOriginalWitness C U).domains x := by
    change b ∈ P.domains x
    rw [← hux, ← S.initial, ← hdomains u huVars]
    exact hb
  exact P.parentProjectedInstance_lift_valueConnected U (S.stages 0) S.initial parent hparent hne hdomains hglue
    (hlinked x hx a haR b hbR) u' u' hu hu hux hux ha

end ImpDichotomy.CSP.ScopedInstance.ReductionStrategy
