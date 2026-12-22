import ImpDichotomy.CSP.NativeVariableEquivalences

/-! # Renaming any target of an actual native expanded cover

Repeated target scopes are permitted. Distinct-parent weakenings retain
their literal source index, and single-parent reflexive clauses retain
their actual predicate. This does not require target scope injectivity.
-/

namespace ImpDichotomy.CSP.Heterogeneous

variable {X Y Z : Type} {A : X → Type} {m l : ℕ}

theorem ExpandedCovering.rename_target {P : System X A m} {parent : Y → X}
    {Q : System Y (fun y => A (parent y)) l} (h : ExpandedCovering P parent Q) (e : Y≃Z) :
    ExpandedCovering P (fun z => parent (e.symm z)) (Q.renameVariables e) := by
  constructor
  intro j
  rcases h.constraint j with ⟨hinj,r,hweak⟩ | ⟨hsame,href⟩
  · left
    refine ⟨?_,r,?_,?_⟩
    · intro i i' hii
      apply hinj
      simpa only [System.renameVariables,Constraint.renameVariables,Constraint.pushForward,
        Equiv.symm_apply_apply] using hii
    · change Set.range (fun i => parent (e.symm (e ((Q.constraint j).scope i)))) ⊆
        (P.constraint r).scopeVariables
      simpa only [Equiv.symm_apply_apply] using hweak.1
    · intro a ha
      exact ((Q.constraint j).renamed_pullback_satisfies_iff e.symm e e.symm_apply_apply
        (fun y => a (parent y))).mpr (hweak.2 ha)
  · right
    constructor
    · intro i i'
      change parent (e.symm (e ((Q.constraint j).scope i)))=
        parent (e.symm (e ((Q.constraint j).scope i')))
      simpa only [Equiv.symm_apply_apply] using hsame i i'
    · intro a
      exact ((Q.constraint j).renamed_pullback_satisfies_iff e.symm e e.symm_apply_apply
        (fun y => a (parent y))).mpr (href a)

end ImpDichotomy.CSP.Heterogeneous
