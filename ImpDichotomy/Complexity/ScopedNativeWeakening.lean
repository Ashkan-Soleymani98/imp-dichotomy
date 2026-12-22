import ImpDichotomy.CSP.ScopedConstraintCarriers
import ImpDichotomy.Complexity.ScopedWeakeningPreorder

/-! # Literal binary weakening comparisons equal the native scoped preorder -/

namespace ImpDichotomy.Complexity.ScopedWeakeningMachine

open Algorithm CSP.Heterogeneous

variable {D : Type} [Fintype D] [DecidableEq D] {n : ℕ}

theorem rowWeak_iff_native (vars : Finset (Fin n)) (domains : CSP.Domains (Fin n) D)
    (hne : ∀x : vars,(domains x.val).Nonempty)
    (small large : CSP.ScopedConstraint (Fin n) D)
    (hs : small.scope⊆vars) (hl : large.scope⊆vars) :
    RowWeak domains small large ↔
      (small.onCarriers vars hs domains).WeakerOrEquivalent (large.onCarriers vars hl domains) := by
  letI : ∀x : vars,Nonempty (domains x.val : Set D) :=
    fun x => Set.nonempty_coe_sort.mpr (hne x)
  constructor
  · rintro ⟨hsub,hrows⟩
    refine ⟨?_,?_⟩
    · intro x hx
      apply (large.onCarriers_scopeVariables vars hl domains x).mpr
      exact hsub ((small.onCarriers_scopeVariables vars hs domains x).mp hx)
    · intro a ha
      have hadm : large.Admissible domains (fun i => (a ⟨i.val,hl i.property⟩).val) :=
        fun i => (a ⟨i.val,hl i.property⟩).property
      exact hrows _ ha hadm
  · intro hweak
    have hsub : small.scope⊆large.scope := by
      intro x hx
      exact (large.onCarriers_scopeVariables vars hl domains ⟨x,hs hx⟩).mp
        (hweak.1 ((small.onCarriers_scopeVariables vars hs domains ⟨x,hs hx⟩).mpr hx))
    refine ⟨hsub,?_⟩
    intro row hrow hadm
    let typed : ∀i : large.scope,(domains i.val : Set D) := fun i => ⟨row i,hadm i⟩
    obtain ⟨a,ha⟩ := (large.onCarriers vars hl domains).exists_assignment_realizing
      (large.onCarriers_scope_injective vars hl domains) typed
    have hlarge : (large.onCarriers vars hl domains).Satisfies a := by
      change (fun i : large.scope => (a ⟨i.val,hl i.property⟩).val)∈large.table
      have heq : (fun i : large.scope => (a ⟨i.val,hl i.property⟩).val)=row :=
        funext (fun i => congrArg Subtype.val (ha i))
      rwa [heq]
    have hsmall := hweak.2 hlarge
    change (fun i : small.scope => (a ⟨i.val,hs i.property⟩).val)∈small.table at hsmall
    have heq : (fun i : small.scope => (a ⟨i.val,hs i.property⟩).val)=
        (fun i : small.scope => row ⟨i.val,hsub i.property⟩) :=
      funext (fun i => congrArg Subtype.val (ha ⟨i.val,hsub i.property⟩))
    rwa [heq] at hsmall

theorem weaker_represents_iff_native (vars : Finset (Fin n)) (domains : CSP.Domains (Fin n) D)
    (hne : ∀x : vars,(domains x.val).Nonempty)
    (small large : CSP.ScopedConstraint (Fin n) D)
    (hs : small.scope⊆vars) (hl : large.scope⊆vars)
    (rawSmall rawLarge : ScopedTableMachine.ConstraintData (D := D))
    (hrawSmall : ScopedTableMachine.Represents small rawSmall)
    (hrawLarge : ScopedTableMachine.Represents large rawLarge) :
    weaker (rawSmall,(rawLarge,List.ofFn domains))=true ↔
      (small.onCarriers vars hs domains).WeakerOrEquivalent (large.onCarriers vars hl domains) := by
  rw [weaker_represents_iff small large rawSmall rawLarge hrawSmall hrawLarge domains]
  exact rowWeak_iff_native vars domains hne small large hs hl

end ImpDichotomy.Complexity.ScopedWeakeningMachine
