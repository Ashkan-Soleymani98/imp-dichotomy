import ImpDichotomy.CSP.OrbitCoverCorrectness

/-!
# Maximal copied-cover relations have key tuples

Zhuk Corollary 8.12.1.  A presentation records an actual finite instance,
an explicit parent map taking each constraint to an original constraint,
and its free variables.  The canonical orbit cover is such a presentation,
and presentations can be rebased along another actual cover.  Maximality
is quantified over these concrete presentations, not assumed orbit closure.
-/

namespace ImpDichotomy.CSP.OrbitCover

open Algebra Relations

variable {D X Y I : Type} {Γ : Language D}

structure Presentation (P : Instance Γ X) (boundary : I → X) where
  carrier : Type
  finite : Finite carrier
  problem : Instance Γ carrier
  parent : carrier → X
  free : I → carrier
  parent_free : ∀ i, parent (free i) = boundary i
  constraint_parent : ∀ c ∈ problem.constraints, c.renameVariables parent ∈ P.constraints

def Presentation.relation {P : Instance Γ X} {boundary : I → X}
    (C : Presentation P boundary) (domains : Domains X D) : Set (∀ i, ↥(domains (boundary i))) :=
  {b | ∃ ψ : C.carrier → D, ψ ∈ C.problem.Solutions ∧
    Respects (domains ∘ C.parent) ψ ∧ ∀ i, ψ (C.free i) = (b i).val}

/-- Rebase a copied instance along another actual parent map.  Its
constraint list is unchanged, and each resulting constraint still maps to
an original constraint. -/
def Presentation.rebase {P : Instance Γ X} {P₀ : Instance Γ Y} {boundary : I → X}
    (C : Presentation P boundary) (p : X → Y)
    (hp : ∀ c ∈ P.constraints, c.renameVariables p ∈ P₀.constraints) :
    Presentation P₀ (p ∘ boundary) where
  carrier := C.carrier
  finite := C.finite
  problem := C.problem
  parent := p ∘ C.parent
  free := C.free
  parent_free := fun i => congrArg p (C.parent_free i)
  constraint_parent := by
    intro c hc
    exact hp (c.renameVariables C.parent) (C.constraint_parent c hc)

theorem Presentation.rebase_relation {P : Instance Γ X} {P₀ : Instance Γ Y} {boundary : I → X}
    (C : Presentation P boundary) (p : X → Y)
    (hp : ∀ c ∈ P.constraints, c.renameVariables p ∈ P₀.constraints)
    (domains : Domains Y D) :
    (C.rebase p hp).relation domains = C.relation (domains ∘ p) := rfl

variable [DecidableEq X]

/-- The actual finite orbit gadget is a covering presentation. -/
noncomputable def canonicalPresentation [Finite X] (P : Instance Γ X)
    (domains : Domains X D) (B : Finset X) (α : BoundaryValues domains B) :
    Presentation P (fun x : B => x.val) where
  carrier := CoverVariable P domains B
  finite := inferInstance
  problem := coverInstance P domains B
  parent := OrbitCover.parent P domains B
  free := freeVariable P domains B α
  parent_free := parent_freeVariable P domains B α
  constraint_parent := fun _ hc => cover_constraint_parent P domains B hc

theorem canonicalPresentation_relation [Finite X] (P : Instance Γ X)
    (domains : Domains X D) (B : Finset X) (α : BoundaryValues domains B) :
    (canonicalPresentation P domains B α).relation domains = orbitRelation P domains B α :=
  coverBoundaryRelation_eq_orbit P domains B α

omit [DecidableEq X] in
theorem mem_self_orbit (P : Instance Γ X) (domains : Domains X D) (B : Finset X)
    (α : BoundaryValues domains B) : α ∈ orbitRelation P domains B α :=
  ⟨fun _ a => a, fun _ ha => ha, rfl⟩

omit [DecidableEq X] in
theorem boundaryRelation_subset_orbit (P : Instance Γ X) (domains : Domains X D) (B : Finset X)
    (α : BoundaryValues domains B) : boundaryRelation P domains B ⊆ orbitRelation P domains B α := by
  intro β hβ
  exact ⟨fun x _ => β x, fun _ _ => hβ, rfl⟩

/-- Corollary 8.12.1, including rebasing to the original instance.  The
maximal relation is the actual projection of `P`; `P` itself is an actual
cover of `P₀` via `p`.  Maximality among concrete finite copied covers
forces every excluded tuple to map to the fixed excluded tuple `α`. -/
theorem keyTuple_of_maximal_cover [Finite X]
    (P : Instance Γ X) (P₀ : Instance Γ Y) (domains : Domains Y D)
    (p : X → Y) (hp : ∀ c ∈ P.constraints, c.renameVariables p ∈ P₀.constraints)
    (B : Finset X) (α : BoundaryValues (domains ∘ p) B)
    (hα : α ∉ boundaryRelation P (domains ∘ p) B)
    (hmax : ∀ C : Presentation P₀ (fun x : B => p x.val),
      α ∉ C.relation domains → C.relation domains ⊆ boundaryRelation P (domains ∘ p) B) :
    IsKeyTuple (boundaryRelation P (domains ∘ p) B) α := by
  classical
  refine ⟨hα, ?_⟩
  intro β hβ
  have hαorbit : α ∈ orbitRelation P (domains ∘ p) B β := by
    by_contra hnot
    let C := (canonicalPresentation P (domains ∘ p) B β).rebase p hp
    have heq : C.relation domains = orbitRelation P (domains ∘ p) B β :=
      canonicalPresentation_relation P (domains ∘ p) B β
    have hsub := hmax C (by rw [heq]; exact hnot)
    have hmem : β ∈ C.relation domains := by
      rw [heq]
      exact mem_self_orbit P (domains ∘ p) B β
    exact hβ (hsub hmem)
  exact hαorbit

end ImpDichotomy.CSP.OrbitCover
