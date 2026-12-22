import ImpDichotomy.CSP.ScopedSubdirectSolutions
import ImpDichotomy.CSP.ReductionStrategy

/-! # Removing unused declared variables without removing constraints

The source variable set in Section 9 consists of occurring variables.
Our finite scoped syntax also permits unused declared variables. This
construction changes only that declared set and retains every original
constraint, including true and false nullaries. Actual solutions extend
back using the explicit nonempty current domains at unused variables.
-/

namespace ImpDichotomy.CSP.ScopedInstance

open Algebra AlgebraicReductions

variable {X D : Type} [DecidableEq X] [DecidableEq D]

def pruneUnused (P : ScopedInstance X D) : ScopedInstance X D where
  vars := P.activeVariables
  domains := P.domains
  constraints := P.constraints
  scopes_subset := by
    intro c hc x hx
    exact (P.mem_activeVariables x).mpr ⟨c,hc,hx⟩

def activeAssignment (P : ScopedInstance X D) (a : P.vars → D) : P.pruneUnused.vars → D :=
  fun x => a ⟨x.val,P.activeVariables_subset x.property⟩

theorem activeAssignment_solution (P : ScopedInstance X D) {a : P.vars → D} (ha : a∈P.Solutions) :
    P.activeAssignment a∈P.pruneUnused.Solutions :=
  ⟨fun x => ha.1 _,fun c hc => ha.2 c hc⟩

theorem solution_extension_of_pruneUnused (P : ScopedInstance X D)
    (hne : P.NonemptyDomains) {a : P.pruneUnused.vars → D} (ha : a∈P.pruneUnused.Solutions) :
    ∃ b∈P.Solutions,P.activeAssignment b=a := by
  classical
  let b : P.vars → D := fun x => if hx : P.Occurs x.val then
    a ⟨x.val,(P.mem_activeVariables x.val).mpr hx⟩ else Classical.choose (hne x.val x.property)
  have hactive (x : P.pruneUnused.vars) : b ⟨x.val,P.activeVariables_subset x.property⟩=a x := by
    have hx := (P.mem_activeVariables x.val).mp x.property
    simp only [b,dif_pos hx]
  refine ⟨b,⟨?_,?_⟩,funext hactive⟩
  · intro x
    dsimp only [b]
    split
    · exact ha.1 _
    · exact Classical.choose_spec (hne x.val x.property)
  · intro c hc
    have hrow : (fun x : c.scope => b ⟨x.val,P.scopes_subset c hc x.property⟩) =
        (fun x : c.scope => a ⟨x.val,(P.mem_activeVariables x.val).mpr ⟨c,hc,x.property⟩⟩) := by
      funext x
      exact hactive ⟨x.val,(P.mem_activeVariables x.val).mpr ⟨c,hc,x.property⟩⟩
    change (fun x : c.scope => b ⟨x.val,P.scopes_subset c hc x.property⟩)∈c.table
    rw [hrow]
    exact ha.2 c hc

theorem solutions_nonempty_iff_pruneUnused (P : ScopedInstance X D) (hne : P.NonemptyDomains) :
    P.Solutions.Nonempty ↔ P.pruneUnused.Solutions.Nonempty := by
  constructor
  · rintro ⟨a,ha⟩; exact ⟨_,P.activeAssignment_solution ha⟩
  · rintro ⟨a,ha⟩
    obtain ⟨b,hb,_⟩ := P.solution_extension_of_pruneUnused hne ha
    exact ⟨b,hb⟩

theorem HasSubdirectSolutions.pruneUnused {P : ScopedInstance X D} (hsub : P.HasSubdirectSolutions) :
    P.pruneUnused.HasSubdirectSolutions := by
  intro x a ha
  obtain ⟨f,hf,hfx⟩ := hsub ⟨x.val,P.activeVariables_subset x.property⟩ a ha
  exact ⟨P.activeAssignment f,P.activeAssignment_solution hf,hfx⟩

@[simp] theorem pruneUnused_withDomains (P : ScopedInstance X D) (domains : Domains X D) :
    (P.withDomains domains).pruneUnused=P.pruneUnused.withDomains domains := rfl

theorem HasReductionType.pruneUnused {r : ℕ} {w : (Fin r → D) → D}
    {P : ScopedInstance X D} {kind : ReductionKind} {A B : ClosedDomains (X := X) w}
    (h : HasReductionType P kind A B) : HasReductionType P.pruneUnused kind A B := by
  refine ⟨h.1,?_⟩
  cases kind with
  | absorbing =>
      obtain ⟨term,ht⟩ := h.2
      exact ⟨term,fun x hx => ht x (P.activeVariables_subset hx)⟩
  | central => exact fun x hx => h.2 x (P.activeVariables_subset hx)
  | pc => exact fun x hx => h.2 x (P.activeVariables_subset hx)
  | linear => exact fun x hx => h.2 x (P.activeVariables_subset hx)

theorem IsMinimalReductionOfType.pruneUnused {r : ℕ} {w : (Fin r → D) → D}
    {P : ScopedInstance X D} {kind : ReductionKind} {A B : ClosedDomains (X := X) w}
    (h : IsMinimalReductionOfType P kind A B) : IsMinimalReductionOfType P.pruneUnused kind A B := by
  refine ⟨h.1.pruneUnused,?_⟩
  cases kind with
  | absorbing =>
      obtain ⟨term,ht⟩ := h.2
      exact ⟨term,fun x hx => ht x (P.activeVariables_subset hx)⟩
  | central => exact fun x hx => h.2 x (P.activeVariables_subset hx)
  | pc => exact fun x hx => h.2 x (P.activeVariables_subset hx)
  | linear => exact fun x hx => h.2 x (P.activeVariables_subset hx)

end ImpDichotomy.CSP.ScopedInstance
