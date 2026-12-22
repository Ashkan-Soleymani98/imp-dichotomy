import ImpDichotomy.CSP.OrbitCoverInstance

/-!
# The copied instance defines exactly a unary-vector orbit

This is the semantic equality in Zhuk Lemma 8.12, with actual original
constraint copies.  The two directions construct the coordinate maps and
the independent internal solution witnesses explicitly.  Current domains
are respected on both sides, including empty domains and unused variables.
-/

namespace ImpDichotomy.CSP.OrbitCover

open Algebra Relations

variable {D X : Type} [DecidableEq X] {Γ : Language D}

def orbitRelation (P : Instance Γ X) (domains : Domains X D) (B : Finset X)
    (α : BoundaryValues domains B) : Set (BoundaryValues domains B) :=
  {β | ∃ f : UnaryVector (fun x : B => ↥(domains x.val)),
    PreservesVector (boundaryRelation P domains B) f ∧ applyVector f α = β}

def coverBoundaryRelation (P : Instance Γ X) (domains : Domains X D) (B : Finset X)
    (α : BoundaryValues domains B) : Set (BoundaryValues domains B) :=
  {β | ∃ ψ : CoverVariable P domains B → D,
    ψ ∈ (coverInstance P domains B).Solutions ∧ Respects (coverDomains P domains B) ψ ∧
      ∀ x : B, ψ (freeVariable P domains B α x) = (β x).val}

/-- Recover the actual coordinate map from each boundary-value slot. -/
def vectorOfAssignment (P : Instance Γ X) (domains : Domains X D) (B : Finset X)
    (ψ : CoverVariable P domains B → D) (hψ : Respects (coverDomains P domains B) ψ) :
    UnaryVector (fun x : B => ↥(domains x.val)) :=
  fun x a => ⟨ψ (.inl ⟨x, a⟩), hψ (.inl ⟨x, a⟩)⟩

theorem vectorOfAssignment_preserves (P : Instance Γ X) (domains : Domains X D) (B : Finset X)
    {ψ : CoverVariable P domains B → D} (hsol : ψ ∈ (coverInstance P domains B).Solutions)
    (hψ : Respects (coverDomains P domains B) ψ) :
    PreservesVector (boundaryRelation P domains B) (vectorOfAssignment P domains B ψ hψ) := by
  intro b hb
  let b' : BoundarySolution P domains B := ⟨b, hb⟩
  refine ⟨ψ ∘ copyVariable P domains B b',
    (mem_coverInstance_solutions P domains B ψ).mp hsol b', respects_copyVariable P domains B hψ b', ?_⟩
  intro x
  simp only [Function.comp_apply, copyVariable, dif_pos x.property]
  rfl

theorem coverBoundary_subset_orbit (P : Instance Γ X) (domains : Domains X D) (B : Finset X)
    (α : BoundaryValues domains B) :
    coverBoundaryRelation P domains B α ⊆ orbitRelation P domains B α := by
  rintro β ⟨ψ, hsol, hψ, hβ⟩
  refine ⟨vectorOfAssignment P domains B ψ hψ, vectorOfAssignment_preserves P domains B hsol hψ, ?_⟩
  funext x
  exact Subtype.ext (hβ x)

/-- A preserving boundary vector has independent original-solution
witnesses for each actual input tuple.  Their internal coordinates occupy
different copies, so no unintended identification is introduced. -/
theorem orbit_subset_coverBoundary (P : Instance Γ X) (domains : Domains X D) (B : Finset X)
    (α : BoundaryValues domains B) :
    orbitRelation P domains B α ⊆ coverBoundaryRelation P domains B α := by
  classical
  rintro β ⟨f, hf, hαβ⟩
  have hwitness (b : BoundarySolution P domains B) :
      ∃ φ : X → D, φ ∈ P.Solutions ∧ Respects domains φ ∧
        ∀ x : B, φ x.val = (f x (b.val x)).val := hf b.val b.property
  choose φ hφsol hφdom hφboundary using hwitness
  let ψ : CoverVariable P domains B → D
    | .inl slot => (f slot.1 slot.2).val
    | .inr internal => φ internal.1 internal.2.val
  have hcopy (b : BoundarySolution P domains B) : ψ ∘ copyVariable P domains B b = φ b := by
    funext x
    by_cases hx : x ∈ B
    · simp only [Function.comp_apply, copyVariable, dif_pos hx, ψ]
      exact (hφboundary b ⟨x, hx⟩).symm
    · simp only [Function.comp_apply, copyVariable, dif_neg hx, ψ]
  refine ⟨ψ, ?_, ?_, ?_⟩
  · apply (mem_coverInstance_solutions P domains B ψ).mpr
    intro b
    rw [hcopy]
    exact hφsol b
  · intro y
    cases y with
    | inl slot => exact (f slot.1 slot.2).property
    | inr internal => exact hφdom internal.1 internal.2.val
  · intro x
    exact congrArg Subtype.val (congrFun hαβ x)

/-- Lemma 8.12: the actual finite copied instance has exactly the desired
boundary unary-vector orbit as its projected solution relation. -/
theorem coverBoundaryRelation_eq_orbit (P : Instance Γ X) (domains : Domains X D) (B : Finset X)
    (α : BoundaryValues domains B) :
    coverBoundaryRelation P domains B α = orbitRelation P domains B α :=
  Set.Subset.antisymm (coverBoundary_subset_orbit P domains B α)
    (orbit_subset_coverBoundary P domains B α)

end ImpDichotomy.CSP.OrbitCover
