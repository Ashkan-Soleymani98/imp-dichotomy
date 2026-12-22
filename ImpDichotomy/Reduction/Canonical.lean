import ImpDichotomy.Semantics

/-!
# Canonical endomorphism gadgets

The canonical instance has one variable for every domain element and a
constraint for every tuple in every named relation table. Its assignments are
solutions exactly when they are endomorphisms. Variable renaming and appending
instances support the later pin-removal construction.
-/

namespace ImpDichotomy

open scoped BigOperators

variable {D X Y : Type} {Γ : Language D}

/-- Rename the variables in a constraint; variables may be identified. -/
def Constraint.renameVariables (c : Constraint Γ X) (ρ : X → Y) : Constraint Γ Y :=
  ⟨c.symbol, ρ ∘ c.scope⟩

@[simp]
theorem Constraint.satisfied_renameVariables (c : Constraint Γ X) (ρ : X → Y)
    (ψ : Y → D) : (c.renameVariables ρ).Satisfied ψ ↔ c.Satisfied (ψ ∘ ρ) :=
  Iff.rfl

/-- Rename every constraint while retaining the full target variable type. -/
def Instance.renameVariables (P : Instance Γ X) (ρ : X → Y) : Instance Γ Y :=
  ⟨P.constraints.map (fun c => c.renameVariables ρ)⟩

@[simp]
theorem Instance.constraints_length_renameVariables (P : Instance Γ X) (ρ : X → Y) :
    (P.renameVariables ρ).constraints.length = P.constraints.length := by
  simp [Instance.renameVariables]

@[simp]
theorem Instance.mem_solutions_renameVariables (P : Instance Γ X) (ρ : X → Y)
    (ψ : Y → D) :
    ψ ∈ (P.renameVariables ρ).Solutions ↔ (ψ ∘ ρ) ∈ P.Solutions := by
  constructor
  · intro h c hc
    exact h (c.renameVariables ρ) (List.mem_map.mpr ⟨c, hc, rfl⟩)
  · intro h c hc
    change c ∈ P.constraints.map (fun c => c.renameVariables ρ) at hc
    obtain ⟨c₀, hc₀, heq⟩ := List.mem_map.mp hc
    subst c
    exact h c₀ hc₀

/-- Conjoin the constraint lists of two instances with the same variables. -/
def Instance.append (P Q : Instance Γ X) : Instance Γ X :=
  ⟨P.constraints ++ Q.constraints⟩

@[simp]
theorem Instance.constraints_length_append (P Q : Instance Γ X) :
    (P.append Q).constraints.length = P.constraints.length + Q.constraints.length := by
  simp [Instance.append]

@[simp]
theorem Instance.mem_solutions_append (P Q : Instance Γ X) (φ : X → D) :
    φ ∈ (P.append Q).Solutions ↔ φ ∈ P.Solutions ∧ φ ∈ Q.Solutions := by
  simp [Instance.Solutions, Instance.append, List.mem_append, or_imp, forall_and]

namespace Reduction

/-- The actual canonical CSP instance encoding all endomorphisms of `Γ`. -/
noncomputable def canonicalGadget (Γ : Language D) : Instance Γ D := by
  classical
  exact ⟨(Finset.univ : Finset (Fin Γ.relationCount)).toList.flatMap (fun r =>
    (Γ.table r).toList.map (fun a => (⟨r, a⟩ : Constraint Γ D)))⟩

/-- The gadget has one constraint for each tuple in each named relation table. -/
theorem canonicalGadget_constraints_length (Γ : Language D) :
    (canonicalGadget Γ).constraints.length =
      ∑ r : Fin Γ.relationCount, (Γ.table r).card := by
  classical
  simp [canonicalGadget]

theorem canonical_constraint_mem (Γ : Language D) (r : Fin Γ.relationCount)
    (a : Fin (Γ.arity r) → D) (ha : a ∈ Γ.table r) :
    (⟨r, a⟩ : Constraint Γ D) ∈ (canonicalGadget Γ).constraints := by
  classical
  exact List.mem_flatMap.mpr ⟨r, by simp, List.mem_map.mpr
    ⟨a, Finset.mem_toList.mpr ha, rfl⟩⟩

/-- Solutions of the canonical gadget are precisely relation-preserving maps. -/
@[simp]
theorem mem_solutions_canonicalGadget (Γ : Language D) (h : D → D) :
    h ∈ (canonicalGadget Γ).Solutions ↔ IsEndomorphism Γ h := by
  classical
  constructor
  · intro hsolution r a ha
    exact hsolution ⟨r, a⟩ (canonical_constraint_mem Γ r a ha)
  · intro hendo c hc
    obtain ⟨r, _, hc⟩ := List.mem_flatMap.mp hc
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hc
    exact hendo r a (Finset.mem_toList.mp ha)

end Reduction

end ImpDichotomy
