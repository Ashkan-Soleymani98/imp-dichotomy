import ImpDichotomy.CSP.KeyCoverFamilies

/-!
# Actual finite conjunctions of independent copied-cover presentations

All boundary variables are shared by their original finite indices.
Internal variables are fresh dependent pairs of a cover index and an
original internal variable.  The actual concatenated constraint list
still maps to original constraints.  Its projected relation is exactly
the conjunction of the actual cover relations, including empty families,
nullary constraints, empty domains and unused internal variables.
-/

namespace ImpDichotomy.CSP.OrbitCover

variable {D Y I J : Type} {Γ : Language D} {P₀ : Instance Γ Y} {boundary : I → Y}

namespace FiniteFamily

abbrev Internal (C : J → Presentation P₀ boundary) (j : J) :=
  {x : (C j).carrier // x ∉ Set.range (C j).free}

abbrev Variable (C : J → Presentation P₀ boundary) := I ⊕ (Σ j : J, Internal C j)

instance finiteVariable [Finite I] [Finite J] (C : J → Presentation P₀ boundary) :
    Finite (Variable C) := by
  letI (j : J) : Finite (C j).carrier := (C j).finite
  infer_instance

def parent (C : J → Presentation P₀ boundary) : Variable C → Y
  | .inl i => boundary i
  | .inr x => (C x.1).parent x.2.val

noncomputable def copyVariable (C : J → Presentation P₀ boundary) (j : J) (x : (C j).carrier) :
    Variable C := by
  classical
  exact if hx : ∃ i, (C j).free i = x then .inl (Classical.choose hx) else .inr ⟨j, ⟨x, hx⟩⟩

@[simp] theorem parent_copyVariable (C : J → Presentation P₀ boundary) (j : J) (x : (C j).carrier) :
    parent C (copyVariable C j x) = (C j).parent x := by
  classical
  unfold copyVariable
  split_ifs with hx
  · change boundary (Classical.choose hx) = (C j).parent x
    exact ((C j).parent_free _).symm.trans (congrArg (C j).parent (Classical.choose_spec hx))
  · rfl

@[simp] theorem copyVariable_free (C : J → Presentation P₀ boundary)
    (hinj : Function.Injective boundary) (j : J) (i : I) :
    copyVariable C j ((C j).free i) = .inl i := by
  classical
  have hx : ∃ q, (C j).free q = (C j).free i := ⟨i, rfl⟩
  rw [copyVariable, dif_pos hx]
  congr 1
  apply hinj
  exact ((C j).parent_free _).symm.trans
    ((congrArg (C j).parent (Classical.choose_spec hx)).trans ((C j).parent_free i))

noncomputable def problem [Fintype J] (C : J → Presentation P₀ boundary) : Instance Γ (Variable C) := by
  classical
  exact ⟨(Finset.univ : Finset J).toList.flatMap
    (fun j => ((C j).problem.renameVariables (copyVariable C j)).constraints)⟩

theorem mem_problem_constraints [Fintype J] (C : J → Presentation P₀ boundary)
    (c : Constraint Γ (Variable C)) : c ∈ (problem C).constraints ↔
      ∃ j : J, ∃ c₀ ∈ (C j).problem.constraints, c₀.renameVariables (copyVariable C j) = c := by
  classical
  simp [problem, Instance.renameVariables, List.mem_flatMap, List.mem_map]

theorem problem_solutions_iff [Fintype J] (C : J → Presentation P₀ boundary) (ψ : Variable C → D) :
    ψ ∈ (problem C).Solutions ↔ ∀ j, (ψ ∘ copyVariable C j) ∈ (C j).problem.Solutions := by
  constructor
  · intro h j c hc
    exact h (c.renameVariables (copyVariable C j))
      ((mem_problem_constraints C _).mpr ⟨j, c, hc, rfl⟩)
  · intro h c hc
    obtain ⟨j, c₀, hc₀, rfl⟩ := (mem_problem_constraints C c).mp hc
    exact h j c₀ hc₀

noncomputable def presentation [Finite I] [Fintype J] (C : J → Presentation P₀ boundary) :
    Presentation P₀ boundary where
  carrier := Variable C
  finite := inferInstance
  problem := problem C
  parent := parent C
  free := Sum.inl
  parent_free := fun _ => rfl
  constraint_parent := by
    intro c hc
    obtain ⟨j, c₀, hc₀, rfl⟩ := (mem_problem_constraints C c).mp hc
    have heq : (c₀.renameVariables (copyVariable C j)).renameVariables (parent C) =
        c₀.renameVariables (C j).parent := by
      cases c₀ with
      | mk symbol scope =>
          simp only [Constraint.renameVariables, Function.comp_def, parent_copyVariable]
    exact (Eq.to_iff (congrArg (fun c => c ∈ P₀.constraints) heq)).mpr ((C j).constraint_parent c₀ hc₀)

/-- Exact actual pp semantics of the finite concatenated instance. -/
theorem presentation_relation [Finite I] [Fintype J] (C : J → Presentation P₀ boundary)
    (hinj : Function.Injective boundary) (domains : Domains Y D) :
    (presentation C).relation domains = {a | ∀ j, a ∈ (C j).relation domains} := by
  classical
  ext a
  constructor
  · rintro ⟨ψ, hψ, hdom, hfree⟩
    intro j
    refine ⟨ψ ∘ copyVariable C j, (problem_solutions_iff C ψ).mp hψ j, ?_, ?_⟩
    · intro x
      have h := hdom (copyVariable C j x)
      simpa only [Function.comp_apply, presentation, parent_copyVariable] using h
    · intro i
      simpa only [Function.comp_apply, copyVariable_free C hinj] using hfree i
  · intro ha
    have hwitness (j : J) : ∃ φ : (C j).carrier → D,
        φ ∈ (C j).problem.Solutions ∧ Respects (domains ∘ (C j).parent) φ ∧
          ∀ i, φ ((C j).free i) = (a i).val := ha j
    choose φ hφsol hφdom hφfree using hwitness
    let ψ : Variable C → D
      | .inl i => (a i).val
      | .inr x => φ x.1 x.2.val
    have hcopy (j : J) : ψ ∘ copyVariable C j = φ j := by
      funext x
      change ψ (copyVariable C j x) = φ j x
      unfold copyVariable
      split_ifs with hx
      · change (a (Classical.choose hx)).val = φ j x
        exact (hφfree j _).symm.trans (congrArg (φ j) (Classical.choose_spec hx))
      · rfl
    refine ⟨ψ, ?_, ?_, fun _ => rfl⟩
    · apply (problem_solutions_iff C ψ).mpr
      intro j
      rw [hcopy]
      exact hφsol j
    · intro x
      cases x with
      | inl i => exact (a i).property
      | inr x => exact hφdom x.1 x.2.val

/-- Different covers share precisely their designated free variables;
there is no accidental equality between two internal variables. -/
theorem overlap_only_free (C : J → Presentation P₀ boundary) {j r : J} (hjr : j ≠ r)
    (x : (C j).carrier) (y : (C r).carrier)
    (hxy : copyVariable C j x = copyVariable C r y) :
    ∃ i : I, (C j).free i = x ∧ (C r).free i = y := by
  classical
  unfold copyVariable at hxy
  split_ifs at hxy with hx hy hy
  · have hi : Classical.choose hx = Classical.choose hy := Sum.inl.inj hxy
    exact ⟨Classical.choose hx, Classical.choose_spec hx, hi ▸ Classical.choose_spec hy⟩
  · have hs : (⟨j, ⟨x, hx⟩⟩ : Σ s : J, Internal C s) = ⟨r, ⟨y, hy⟩⟩ := Sum.inr.inj hxy
    exact (hjr (congrArg Sigma.fst hs)).elim

theorem problem_constraints_length [Fintype J] (C : J → Presentation P₀ boundary) :
    (problem C).constraints.length = ∑ j, (C j).problem.constraints.length := by
  classical
  simp [problem, List.length_flatMap, Instance.renameVariables]

end FiniteFamily

namespace KeyFamily

noncomputable def conjunction [Finite I] {domains : Domains Y D}
    {background : Set (FreeValues domains boundary)} (K : KeyFamily P₀ domains boundary background) :
    Presentation P₀ boundary := FiniteFamily.presentation K.cover

theorem conjunction_disjoint [Finite I] {domains : Domains Y D}
    {background : Set (FreeValues domains boundary)} (K : KeyFamily P₀ domains boundary background)
    (hinj : Function.Injective boundary) : Disjoint background (K.conjunction.relation domains) := by
  apply Set.disjoint_left.mpr
  intro a ha hsol
  apply K.impossible
  exact ⟨a, ha, (Eq.to_iff (congrArg (fun R => a ∈ R)
    (FiniteFamily.presentation_relation K.cover hinj domains))).mp hsol⟩

end KeyFamily
end ImpDichotomy.CSP.OrbitCover
