import ImpDichotomy.CSP.TreePropagation

/-!
# Actual variables and assignments of propagation trees

The variables of a constraint node are disjoint sums of its child variables.
Its `j`th argument is the root of the `j`th child. Thus each child is copied
independently, and the only gluing occurs at its root. The equivalence
`accepts_iff_exists_assignment` proves that the recursive propagation
semantics is exactly the solution semantics of this finite tree formula.
-/

namespace ImpDichotomy.CSP.ScopedInstance.PropagationTree

variable {X D : Type} {P : ScopedInstance X D}

/-- Actual variable occurrences, after root gluing. Different branches are
disjoint by the sigma constructor, even if their parent labels coincide. -/
def Variables : {x : X} → PropagationTree P x → Type
  | _, .leaf _ => Unit
  | _, .node c _ _ children => (j : c.scope) × Variables (children j)

instance finiteVariables {x : X} (T : PropagationTree P x) : Finite T.Variables := by
  induction T with
  | leaf x => exact inferInstanceAs (Finite Unit)
  | node c hc root children ih =>
      letI := fun j => ih j
      exact inferInstanceAs (Finite ((j : c.scope) × (children j).Variables))

def rootVariable : {x : X} → (T : PropagationTree P x) → T.Variables
  | _, .leaf _ => ()
  | _, .node _ _ root children => ⟨root, rootVariable (children root)⟩

/-- Parent labels give the original domain at every copied variable. -/
def parent : {x : X} → (T : PropagationTree P x) → T.Variables → X
  | _, .leaf x, _ => x
  | _, .node c _ _ children, v => parent (children v.1) v.2

@[simp] theorem parent_rootVariable {x : X} (T : PropagationTree P x) :
    T.parent T.rootVariable = x := by
  induction T with
  | leaf x => rfl
  | node c hc root children ih => exact ih root

/-- A global assignment satisfies every actual constraint occurrence and
every leaf-domain restriction. -/
def IsSolution (domains : Domains X D) : {x : X} → (T : PropagationTree P x) →
    (T.Variables → D) → Prop
  | _, .leaf x, φ => φ () ∈ domains x
  | _, .node c _ _ children, φ =>
      (fun j => φ ⟨j, rootVariable (children j)⟩) ∈ c.table ∧
      ∀ j, IsSolution domains (children j) (fun v => φ ⟨j, v⟩)

theorem IsSolution.respects_domains {domains : Domains X D} {x : X}
    {T : PropagationTree P x} {φ : T.Variables → D} (hφ : T.IsSolution domains φ)
    (v : T.Variables) : φ v ∈ domains (T.parent v) := by
  induction T with
  | leaf x => cases v; exact hφ
  | node c hc root children ih =>
      obtain ⟨j, v⟩ := v
      exact ih j (hφ.2 j) v

/-- The recursive existential interpretation is the actual solution
projection at the distinguished copied variable. -/
theorem accepts_iff_exists_assignment (domains : Domains X D) {x : X}
    (T : PropagationTree P x) (a : D) :
    T.Accepts domains a ↔ ∃ φ : T.Variables → D,
      T.IsSolution domains φ ∧ φ T.rootVariable = a := by
  classical
  induction T generalizing a with
  | leaf x =>
      constructor
      · intro ha
        exact ⟨fun _ => a, ha, rfl⟩
      · rintro ⟨φ, hφ, heq⟩
        exact heq ▸ hφ
  | node c hc root children ih =>
      constructor
      · rintro ⟨u, hu, hur, hchildren⟩
        choose φ hφ hroot using fun j => (ih j (u j)).mp (hchildren j)
        refine ⟨fun v => φ v.1 v.2, ⟨?_, hφ⟩, ?_⟩
        · change (fun j => φ j (children j).rootVariable) ∈ c.table
          simpa only [hroot] using hu
        · exact (hroot root).trans hur
      · rintro ⟨φ, hφ, heq⟩
        refine ⟨fun j => φ ⟨j, (children j).rootVariable⟩, hφ.1, heq, ?_⟩
        intro j
        exact (ih j _).mpr ⟨fun v => φ ⟨j, v⟩, hφ.2 j, rfl⟩

theorem has_solution_iff (domains : Domains X D) {x : X}
    (T : PropagationTree P x) :
    (∃ φ : T.Variables → D, T.IsSolution domains φ) ↔ ∃ a, T.Accepts domains a := by
  constructor
  · rintro ⟨φ, hφ⟩
    exact ⟨φ T.rootVariable, (T.accepts_iff_exists_assignment domains _).mpr ⟨φ, hφ, rfl⟩⟩
  · rintro ⟨a, ha⟩
    obtain ⟨φ, hφ, _⟩ := (T.accepts_iff_exists_assignment domains a).mp ha
    exact ⟨φ, hφ⟩

theorem solution_of_original {domains : Domains X D} {φ : P.vars → D}
    (hφ : φ ∈ (P.withDomains domains).Solutions) {x : X}
    (T : PropagationTree P x) (hx : x ∈ P.vars) :
    ∃ ψ : T.Variables → D, T.IsSolution domains ψ ∧ ψ T.rootVariable = φ ⟨x, hx⟩ :=
  (T.accepts_iff_exists_assignment domains _).mp (T.accepts_of_solution hφ hx)

end ImpDichotomy.CSP.ScopedInstance.PropagationTree
