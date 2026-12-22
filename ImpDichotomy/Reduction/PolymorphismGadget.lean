import ImpDichotomy.Reduction.PrimitivePositive

/-!
# The actual canonical gadget of all polymorphisms of a fixed arity

Variables are all domain-valued columns of height `m`. Each named relation
contributes every scope whose rows belong to its original table. A solution
of this finite instance is exactly an `m`-ary polymorphism, including `m = 0`.
-/

namespace ImpDichotomy.Reduction

variable {D : Type} [Fintype D]

noncomputable def powerScopes (Γ : Language D) (m : ℕ) (r : Fin Γ.relationCount) :
    Finset (Fin (Γ.arity r) → (Fin m → D)) := by
  classical
  exact Finset.univ.filter (fun scope => ∀ row : Fin m, (fun j => scope j row) ∈ Γ.table r)

@[simp] theorem mem_powerScopes (Γ : Language D) (m : ℕ) (r : Fin Γ.relationCount)
    (scope : Fin (Γ.arity r) → (Fin m → D)) :
    scope ∈ powerScopes Γ m r ↔ ∀ row : Fin m, (fun j => scope j row) ∈ Γ.table r := by
  classical
  simp only [powerScopes, Finset.mem_filter, Finset.mem_univ, true_and]

noncomputable def polymorphismGadget (Γ : Language D) (m : ℕ) : Instance Γ (Fin m → D) := by
  classical
  exact ⟨(Finset.univ : Finset (Fin Γ.relationCount)).toList.flatMap (fun r =>
    (powerScopes Γ m r).toList.map (fun scope => (⟨r, scope⟩ : Constraint Γ (Fin m → D))))⟩

theorem polymorphismGadget_constraint_mem (Γ : Language D) (m : ℕ) (r : Fin Γ.relationCount)
    (scope : Fin (Γ.arity r) → (Fin m → D))
    (hscope : ∀ row : Fin m, (fun j => scope j row) ∈ Γ.table r) :
    (⟨r, scope⟩ : Constraint Γ (Fin m → D)) ∈ (polymorphismGadget Γ m).constraints := by
  classical
  exact List.mem_flatMap.mpr ⟨r, by simp, List.mem_map.mpr
    ⟨scope, Finset.mem_toList.mpr ((mem_powerScopes Γ m r scope).mpr hscope), rfl⟩⟩

@[simp] theorem mem_solutions_polymorphismGadget (Γ : Language D) (m : ℕ)
    (t : (Fin m → D) → D) :
    t ∈ (polymorphismGadget Γ m).Solutions ↔ Preserves Γ t := by
  classical
  constructor
  · intro hsol r rows hrows
    let scope : Fin (Γ.arity r) → (Fin m → D) := fun j i => rows i j
    exact hsol ⟨r, scope⟩ (polymorphismGadget_constraint_mem Γ m r scope hrows)
  · intro hpres c hc
    obtain ⟨r, _, hc⟩ := List.mem_flatMap.mp hc
    obtain ⟨scope, hscope, rfl⟩ := List.mem_map.mp hc
    exact hpres r (fun i j => scope j i)
      ((mem_powerScopes Γ m r scope).mp (Finset.mem_toList.mp hscope))

theorem polymorphismGadget_constraint_count (Γ : Language D) (m : ℕ) :
    (polymorphismGadget Γ m).constraints.length =
      ∑ r : Fin Γ.relationCount, (powerScopes Γ m r).card := by
  classical
  simp [polymorphismGadget]

end ImpDichotomy.Reduction
