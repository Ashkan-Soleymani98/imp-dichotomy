import ImpDichotomy.CSP.ConstraintPaths

/-!
# Finite projected constraints with current heterogeneous domains

A table is indexed by the distinct variables of its finite scope, so repeated
positions of an original constraint always receive the same value. Projection
first restricts to the current domains and then projects the finite table.
An instance projection drops constraints with disjoint scope, as in Zhuk
Section 3.6. Nullary constraints of the original instance are retained by the
original-instance adapter, and are deliberately dropped by that projection.
-/

namespace ImpDichotomy.CSP

open Algebra

variable {X D : Type} [DecidableEq X] [DecidableEq D]

structure ScopedConstraint (X D : Type) where
  scope : Finset X
  table : Finset (scope → D)

namespace ScopedConstraint

def Admissible (c : ScopedConstraint X D) (domains : Domains X D) (a : c.scope → D) : Prop :=
  ∀ x, a x ∈ domains x.val

instance admissibleDecidable (c : ScopedConstraint X D) (domains : Domains X D) (a : c.scope → D) :
    Decidable (c.Admissible domains a) := by unfold Admissible; infer_instance

def admissibleTable (c : ScopedConstraint X D) (domains : Domains X D) : Finset (c.scope → D) :=
  c.table.filter (c.Admissible domains)

omit [DecidableEq X] in
theorem mem_admissibleTable (c : ScopedConstraint X D) (domains : Domains X D) (a : c.scope → D) :
    a ∈ c.admissibleTable domains ↔ a ∈ c.table ∧ c.Admissible domains a := by
  simp [admissibleTable]

def project (c : ScopedConstraint X D) (domains : Domains X D) (A : Finset X) : ScopedConstraint X D where
  scope := c.scope ∩ A
  table := (c.admissibleTable domains).image (fun a x => a ⟨x.val, (Finset.mem_inter.mp x.property).1⟩)

theorem mem_project_table (c : ScopedConstraint X D) (domains : Domains X D) (A : Finset X)
    (b : (c.project domains A).scope → D) :
    b ∈ (c.project domains A).table ↔ ∃ a ∈ c.table, c.Admissible domains a ∧
      ∀ x : ↥(c.scope ∩ A), a ⟨x.val, (Finset.mem_inter.mp x.property).1⟩ = b x := by
  simp only [project, Finset.mem_image, mem_admissibleTable]
  constructor
  · rintro ⟨a, ⟨ha, hadm⟩, rfl⟩
    exact ⟨a, ha, hadm, fun _ => rfl⟩
  · rintro ⟨a, ha, hadm, heq⟩
    exact ⟨a, ⟨ha, hadm⟩, funext heq⟩

theorem project_table_admissible (c : ScopedConstraint X D) (domains : Domains X D) (A : Finset X)
    {b : (c.project domains A).scope → D} (hb : b ∈ (c.project domains A).table) :
    (c.project domains A).Admissible domains b := by
  obtain ⟨a, ha, hadm, heq⟩ := (c.mem_project_table domains A b).mp hb
  intro x
  rw [← heq x]
  exact hadm _

/-- Relation-table closure is preserved by restriction and projection. -/
theorem project_closed {r : ℕ} {t : (Fin r → D) → D}
    (c : ScopedConstraint X D) (domains : Domains X D) (A : Finset X)
    (hc : ∀ a : Fin r → c.scope → D, (∀ i, a i ∈ c.table) →
      (fun x => t (fun i => a i x)) ∈ c.table)
    (hdomains : ∀ x, IsSubuniverse t (domains x : Set D)) :
    ∀ b : Fin r → (c.project domains A).scope → D,
      (∀ i, b i ∈ (c.project domains A).table) →
        (fun x => t (fun i => b i x)) ∈ (c.project domains A).table := by
  classical
  intro b hb
  choose a ha hadm heq using fun i => (c.mem_project_table domains A (b i)).mp (hb i)
  apply (c.mem_project_table domains A _).mpr
  refine ⟨fun x => t (fun i => a i x), hc a ha, ?_, ?_⟩
  · intro x
    exact hdomains x.val _ (fun i => hadm i x)
  · intro x
    exact congrArg t (funext (fun i => heq i x))

end ScopedConstraint

/-- The ambient type may contain unused variables; assignments are defined
only on the actual finite variable set, including when the domain is empty. -/
structure ScopedInstance (X D : Type) where
  vars : Finset X
  domains : Domains X D
  constraints : List (ScopedConstraint X D)
  scopes_subset : ∀ c ∈ constraints, c.scope ⊆ vars

namespace ScopedInstance

def Satisfies (P : ScopedInstance X D) (φ : P.vars → D)
    (c : ScopedConstraint X D) (hc : c ∈ P.constraints) : Prop :=
  (fun x : c.scope => φ ⟨x.val, P.scopes_subset c hc x.property⟩) ∈ c.table

def Solutions (P : ScopedInstance X D) : Set (P.vars → D) :=
  {φ | (∀ x, φ x ∈ P.domains x.val) ∧ ∀ c hc, P.Satisfies φ c hc}

def projectedConstraints (P : ScopedInstance X D) (A : Finset X) : List (ScopedConstraint X D) :=
  P.constraints.filterMap (fun c => if (c.scope ∩ A).Nonempty then some (c.project P.domains A) else none)

theorem mem_projectedConstraints (P : ScopedInstance X D) (A : Finset X) (c' : ScopedConstraint X D) :
    c' ∈ P.projectedConstraints A ↔ ∃ c ∈ P.constraints,
      (c.scope ∩ A).Nonempty ∧ c.project P.domains A = c' := by
  simp only [projectedConstraints, List.mem_filterMap]
  constructor
  · rintro ⟨c, hc, h⟩
    split_ifs at h with hne
    · exact ⟨c, hc, hne, Option.some.inj h⟩
  · rintro ⟨c, hc, hne, rfl⟩
    exact ⟨c, hc, by simp [hne]⟩

def project (P : ScopedInstance X D) (A : Finset X) : ScopedInstance X D where
  vars := P.vars ∩ A
  domains := P.domains
  constraints := P.projectedConstraints A
  scopes_subset := by
    intro c' hc'
    obtain ⟨c, hc, hne, rfl⟩ := (P.mem_projectedConstraints A c').mp hc'
    intro x hx
    exact Finset.mem_inter.mpr ⟨P.scopes_subset c hc (Finset.mem_inter.mp hx).1,
      (Finset.mem_inter.mp hx).2⟩

def restrictAssignment (P : ScopedInstance X D) (A : Finset X) (φ : P.vars → D) :
    (P.project A).vars → D := fun x => φ ⟨x.val, (Finset.mem_inter.mp x.property).1⟩

theorem project_preserves_solution (P : ScopedInstance X D) (A : Finset X)
    {φ : P.vars → D} (hφ : φ ∈ P.Solutions) :
    P.restrictAssignment A φ ∈ (P.project A).Solutions := by
  constructor
  · intro x
    exact hφ.1 ⟨x.val, (Finset.mem_inter.mp x.property).1⟩
  · intro c' hc'
    obtain ⟨c, hc, hne, rfl⟩ := (P.mem_projectedConstraints A c').mp hc'
    apply (c.mem_project_table P.domains A _).mpr
    exact ⟨_, hφ.2 c hc, fun x => hφ.1 _, fun _ => rfl⟩

theorem projectedConstraints_length_le (P : ScopedInstance X D) (A : Finset X) :
    (P.project A).constraints.length ≤ P.constraints.length := List.length_filterMap_le _ _

/-- Active variables are those occurring in at least one constraint scope. -/
def activeVariables (P : ScopedInstance X D) : Finset X :=
  P.constraints.foldr (fun c acc => c.scope ∪ acc) ∅

def Occurs (P : ScopedInstance X D) (x : X) : Prop := ∃ c ∈ P.constraints, x ∈ c.scope

omit [DecidableEq D] in
theorem mem_activeVariables (P : ScopedInstance X D) (x : X) :
    x ∈ P.activeVariables ↔ P.Occurs x := by
  have h (cs : List (ScopedConstraint X D)) :
      x ∈ cs.foldr (fun c acc => c.scope ∪ acc) ∅ ↔ ∃ c ∈ cs, x ∈ c.scope := by
    induction cs with
    | nil => simp
    | cons c cs ih => simp [ih]
  exact h P.constraints

omit [DecidableEq D] in
theorem activeVariables_subset (P : ScopedInstance X D) : P.activeVariables ⊆ P.vars := by
  intro x hx
  obtain ⟨c, hc, hxc⟩ := (P.mem_activeVariables x).mp hx
  exact P.scopes_subset c hc hxc

/-- A fragmentation must contain an occurring variable on both sides;
unused variables alone do not make an instance fragmented. -/
def IsFragmented (P : ScopedInstance X D) : Prop :=
  ∃ A : Finset X, A ⊆ P.vars ∧
    (∃ x ∈ A, P.Occurs x) ∧ (∃ y ∈ P.vars \ A, P.Occurs y) ∧
    ∀ c ∈ P.constraints, c.scope ⊆ A ∨ c.scope ⊆ P.vars \ A

def HasSubdirectSolutions (P : ScopedInstance X D) : Prop :=
  ∀ x : P.vars, ∀ a ∈ P.domains x.val, ∃ φ ∈ P.Solutions, φ x = a

/-- Separated projections reconstruct every constraint. False nullary
constraints must be retained as a separate feasibility condition because
the Section 3.6 projection deliberately drops disjoint scopes. -/
theorem solution_of_separated_projections (P : ScopedInstance X D) (A : Finset X)
    (hsep : ∀ c ∈ P.constraints, c.scope ⊆ A ∨ c.scope ⊆ P.vars \ A)
    (hnull : ∀ c ∈ P.constraints, ¬ c.scope.Nonempty → c.table.Nonempty)
    (φ : P.vars → D) (hdom : ∀ x, φ x ∈ P.domains x.val)
    (hA : P.restrictAssignment A φ ∈ (P.project A).Solutions)
    (hB : P.restrictAssignment (P.vars \ A) φ ∈ (P.project (P.vars \ A)).Solutions) :
    φ ∈ P.Solutions := by
  refine ⟨hdom, ?_⟩
  intro c hc
  by_cases hne : c.scope.Nonempty
  · have lift (B : Finset X) (hscope : c.scope ⊆ B)
        (hproj : P.restrictAssignment B φ ∈ (P.project B).Solutions) : P.Satisfies φ c hc := by
      have hinter : (c.scope ∩ B).Nonempty := by
        obtain ⟨x, hx⟩ := hne
        exact ⟨x, Finset.mem_inter.mpr ⟨hx, hscope hx⟩⟩
      have hmem : c.project P.domains B ∈ (P.project B).constraints :=
        (P.mem_projectedConstraints B _).mpr ⟨c, hc, hinter, rfl⟩
      obtain ⟨a, ha, hadm, heq⟩ := (c.mem_project_table P.domains B _).mp (hproj.2 _ hmem)
      have heqφ : a = fun x : c.scope => φ ⟨x.val, P.scopes_subset c hc x.property⟩ := by
        funext x
        exact heq ⟨x.val, Finset.mem_inter.mpr ⟨x.property, hscope x.property⟩⟩
      change (fun x : c.scope => φ ⟨x.val, P.scopes_subset c hc x.property⟩) ∈ c.table
      rw [← heqφ]
      exact ha
    rcases hsep c hc with h | h
    · exact lift A h hA
    · exact lift (P.vars \ A) h hB
  · obtain ⟨a, ha⟩ := hnull c hc hne
    have heq : a = fun x : c.scope => φ ⟨x.val, P.scopes_subset c hc x.property⟩ := by
      funext x
      exact False.elim (hne ⟨x.val, x.property⟩)
    change (fun x : c.scope => φ ⟨x.val, P.scopes_subset c hc x.property⟩) ∈ c.table
    rw [← heq]
    exact ha

end ScopedInstance

section OriginalAdapter

variable [Fintype X] [Fintype D] {Γ : Language D}

def originalScope (c : Constraint Γ X) : Finset X := Finset.univ.image c.scope

def scopedConstraintOf (c : Constraint Γ X) : ScopedConstraint X D where
  scope := originalScope c
  table := Finset.univ.filter (fun a => (fun i => a ⟨c.scope i, Finset.mem_image.mpr ⟨i, by simp, rfl⟩⟩) ∈ Γ.table c.symbol)

def scopedInstanceOf (P : Instance Γ X) (domains : Domains X D) : ScopedInstance X D where
  vars := Finset.univ
  domains := domains
  constraints := P.constraints.map scopedConstraintOf
  scopes_subset := fun _ _ _ _ => Finset.mem_univ _

def allVariablesAssignment (P : Instance Γ X) (domains : Domains X D) (φ : X → D) :
    (scopedInstanceOf P domains).vars → D := fun x => φ x.val

def allVariablesAssignmentEquiv (P : Instance Γ X) (domains : Domains X D) :
    (X → D) ≃ ((scopedInstanceOf P domains).vars → D) where
  toFun := allVariablesAssignment P domains
  invFun φ x := φ ⟨x, Finset.mem_univ x⟩
  left_inv _ := rfl
  right_inv _ := rfl

theorem scopedInstanceOf_solution_iff (P : Instance Γ X) (domains : Domains X D) (φ : X → D) :
    allVariablesAssignment P domains φ ∈ (scopedInstanceOf P domains).Solutions ↔
      φ ∈ P.Solutions ∧ Respects domains φ := by
  constructor
  · rintro ⟨hdom, hcs⟩
    constructor
    · intro c hc
      have h := hcs (scopedConstraintOf c) (List.mem_map.mpr ⟨c, hc, rfl⟩)
      exact (Finset.mem_filter.mp h).2
    · intro x
      exact hdom ⟨x, Finset.mem_univ x⟩
  · rintro ⟨hsol, hdom⟩
    refine ⟨fun x => hdom x.val, ?_⟩
    intro c' hc'
    obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hc'
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hsol c hc⟩

omit [Fintype X] in
theorem scopedConstraintOf_closed {r : ℕ} {t : (Fin r → D) → D}
    (ht : Preserves Γ t) (c : Constraint Γ X) :
    ∀ a : Fin r → (scopedConstraintOf c).scope → D,
      (∀ i, a i ∈ (scopedConstraintOf c).table) →
        (fun x => t (fun i => a i x)) ∈ (scopedConstraintOf c).table := by
  intro a ha
  apply Finset.mem_filter.mpr
  refine ⟨Finset.mem_univ _, ?_⟩
  exact ht c.symbol _ (fun i => (Finset.mem_filter.mp (ha i)).2)

end OriginalAdapter

end ImpDichotomy.CSP
