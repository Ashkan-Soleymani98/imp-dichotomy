import ImpDichotomy.CSP.KeyRelations
import ImpDichotomy.CSP.ArcConsistency
import ImpDichotomy.Reduction.Canonical

/-!
# The actual copied instance for a unary-vector orbit

Zhuk Lemma 8.12: boundary variables have one slot for each value in their
current domain; every actual boundary solution gets a fresh copy of the
internal variables and every original constraint.  All copied constraints
map to original constraints under the explicit parent map.  Internal
variables from different solution tuples are distinct.

The finite list uses classical enumeration of the actual projected solution
relation.  This is a mathematical pp-cover construction, not a polynomial
time algorithm for enumerating that relation.
-/

namespace ImpDichotomy.CSP.OrbitCover

open Algebra Relations

variable {D X : Type} [DecidableEq X] {Γ : Language D}

abbrev BoundaryValues (domains : Domains X D) (B : Finset X) :=
  ∀ x : B, ↥(domains x.val)

def boundaryRelation (P : Instance Γ X) (domains : Domains X D) (B : Finset X) :
    Set (BoundaryValues domains B) :=
  {b | ∃ φ : X → D, φ ∈ P.Solutions ∧ Respects domains φ ∧
    ∀ x : B, φ x.val = (b x).val}

abbrev BoundarySolution (P : Instance Γ X) (domains : Domains X D) (B : Finset X) :=
  ↥(boundaryRelation P domains B)

abbrev CoverVariable (P : Instance Γ X) (domains : Domains X D) (B : Finset X) :=
  (Σ x : B, ↥(domains x.val)) ⊕ (BoundarySolution P domains B × {x : X // x ∉ B})

def parent (P : Instance Γ X) (domains : Domains X D) (B : Finset X) :
    CoverVariable P domains B → X
  | .inl slot => slot.1.val
  | .inr internal => internal.2.val

def coverDomains (P : Instance Γ X) (domains : Domains X D) (B : Finset X) :
    Domains (CoverVariable P domains B) D := domains ∘ parent P domains B

def copyVariable (P : Instance Γ X) (domains : Domains X D) (B : Finset X)
    (b : BoundarySolution P domains B) (x : X) : CoverVariable P domains B :=
  if hx : x ∈ B then .inl ⟨⟨x, hx⟩, b.val ⟨x, hx⟩⟩ else .inr (b, ⟨x, hx⟩)

@[simp]
theorem parent_copyVariable (P : Instance Γ X) (domains : Domains X D) (B : Finset X)
    (b : BoundarySolution P domains B) (x : X) :
    parent P domains B (copyVariable P domains B b x) = x := by
  unfold copyVariable
  split_ifs <;> rfl

theorem copyVariable_injective (P : Instance Γ X) (domains : Domains X D) (B : Finset X)
    (b : BoundarySolution P domains B) : Function.Injective (copyVariable P domains B b) := by
  intro x y hxy
  have h := congrArg (parent P domains B) hxy
  simpa only [parent_copyVariable] using h

def freeVariable (P : Instance Γ X) (domains : Domains X D) (B : Finset X)
    (α : BoundaryValues domains B) (x : B) : CoverVariable P domains B :=
  .inl ⟨x, α x⟩

omit [DecidableEq X] in
@[simp]
theorem parent_freeVariable (P : Instance Γ X) (domains : Domains X D) (B : Finset X)
    (α : BoundaryValues domains B) (x : B) :
    parent P domains B (freeVariable P domains B α x) = x.val := rfl

omit [DecidableEq X] in
theorem freeVariable_injective (P : Instance Γ X) (domains : Domains X D) (B : Finset X)
    (α : BoundaryValues domains B) : Function.Injective (freeVariable P domains B α) := by
  intro x y hxy
  apply Subtype.ext
  exact congrArg (parent P domains B) hxy

/-- The actual finite conjunction of renamed copies of the original
constraint list, one for each actual projected solution tuple. -/
noncomputable def coverInstance (P : Instance Γ X) (domains : Domains X D) (B : Finset X) :
    Instance Γ (CoverVariable P domains B) := by
  classical
  letI : Fintype (BoundarySolution P domains B) := Fintype.ofFinite _
  exact ⟨(Finset.univ : Finset (BoundarySolution P domains B)).toList.flatMap
    (fun b => (P.renameVariables (copyVariable P domains B b)).constraints)⟩

theorem mem_coverInstance_constraints (P : Instance Γ X) (domains : Domains X D) (B : Finset X)
    (c : Constraint Γ (CoverVariable P domains B)) :
    c ∈ (coverInstance P domains B).constraints ↔
      ∃ b : BoundarySolution P domains B, ∃ c₀ ∈ P.constraints,
        c₀.renameVariables (copyVariable P domains B b) = c := by
  classical
  simp [coverInstance, Instance.renameVariables, List.mem_flatMap, List.mem_map]

/-- Every copied constraint maps exactly to an original constraint; repeated
scope positions and nullary constraints use the same renaming operation. -/
theorem cover_constraint_parent (P : Instance Γ X) (domains : Domains X D) (B : Finset X)
    {c : Constraint Γ (CoverVariable P domains B)}
    (hc : c ∈ (coverInstance P domains B).constraints) :
    c.renameVariables (parent P domains B) ∈ P.constraints := by
  obtain ⟨b, c₀, hc₀, rfl⟩ := (mem_coverInstance_constraints P domains B c).mp hc
  have heq : (c₀.renameVariables (copyVariable P domains B b)).renameVariables
      (parent P domains B) = c₀ := by
    cases c₀ with
    | mk symbol scope =>
      simp [Constraint.renameVariables, Function.comp_def]
  exact (Eq.to_iff (congrArg (fun c => c ∈ P.constraints) heq)).mpr hc₀

theorem mem_coverInstance_solutions (P : Instance Γ X) (domains : Domains X D) (B : Finset X)
    (ψ : CoverVariable P domains B → D) :
    ψ ∈ (coverInstance P domains B).Solutions ↔
      ∀ b : BoundarySolution P domains B, (ψ ∘ copyVariable P domains B b) ∈ P.Solutions := by
  constructor
  · intro h b c hc
    exact h (c.renameVariables (copyVariable P domains B b))
      ((mem_coverInstance_constraints P domains B _).mpr ⟨b, c, hc, rfl⟩)
  · intro h c hc
    obtain ⟨b, c₀, hc₀, rfl⟩ := (mem_coverInstance_constraints P domains B c).mp hc
    exact h b c₀ hc₀

theorem respects_copyVariable (P : Instance Γ X) (domains : Domains X D) (B : Finset X)
    {ψ : CoverVariable P domains B → D} (hψ : Respects (coverDomains P domains B) ψ)
    (b : BoundarySolution P domains B) : Respects domains (ψ ∘ copyVariable P domains B b) := by
  intro x
  have hx := hψ (copyVariable P domains B b x)
  simpa only [coverDomains, Function.comp_apply, parent_copyVariable] using hx

omit [DecidableEq X] in
theorem coverDomains_closed (P : Instance Γ X) (domains : Domains X D) (B : Finset X)
    {k : ℕ} {w : (Fin k → D) → D}
    (hdomains : ∀ x, IsSubuniverse w (domains x : Set D)) :
    ∀ y, IsSubuniverse w (coverDomains P domains B y : Set D) :=
  fun y => hdomains (parent P domains B y)

theorem coverInstance_constraints_length (P : Instance Γ X) (domains : Domains X D) (B : Finset X) :
    (coverInstance P domains B).constraints.length =
      (boundaryRelation P domains B).ncard * P.constraints.length := by
  classical
  letI : Fintype (BoundarySolution P domains B) := Fintype.ofFinite _
  have hcard : Fintype.card (BoundarySolution P domains B) = (boundaryRelation P domains B).ncard := by
    rw [← Nat.card_eq_fintype_card]
    exact Nat.card_coe_set_eq _
  simp [coverInstance, List.length_flatMap, hcard]

end ImpDichotomy.CSP.OrbitCover
