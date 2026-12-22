import ImpDichotomy.Algorithm.NumberedEqualities
import ImpDichotomy.Complexity.Syntax

/-! # Exact decomposition of the numbered equality-expanded CSP -/

namespace ImpDichotomy.Reduction.EqualitySource

open Algorithm.NumberedEqualities Complexity

variable {D X : Type} [Fintype D] {Γ : Language D}

def parts (c : Constraint (language Γ) X) : List (Constraint Γ X) × List (X × X) :=
  match h : finSumFinEquiv.symm c.symbol with
  | .inl r =>
    let scope : Fin (Γ.arity r) → X := fun j =>
      c.scope (Fin.cast (congrArg (familyArity Γ) h.symm) j)
    ([⟨r, scope⟩], [])
  | .inr _ =>
    let scope : Fin 2 → X := fun j =>
      c.scope (Fin.cast (congrArg (familyArity Γ) h.symm) j)
    ([], [(scope 0, scope 1)])

theorem parts_correct (c : Constraint (language Γ) X) (assignment : X → D) :
    c.Satisfied assignment ↔
      (∀ original ∈ (parts c).1, original.Satisfied assignment) ∧
      ∀ edge ∈ (parts c).2, assignment edge.1 = assignment edge.2 := by
  classical
  unfold parts
  split
  next r h =>
    have ht := Algorithm.tuple_mem_cast_iff (familyArity Γ) (familyTable Γ)
      h.symm (assignment ∘ c.scope)
    simpa only [Constraint.Satisfied, language, Algorithm.NumberedSingletons.numberedLanguage,
      familyTable, List.mem_singleton, forall_eq, List.not_mem_nil, IsEmpty.forall_iff, and_true,
      Function.comp_def, forall_true_iff] using ht.symm
  next i h =>
    have ht := Algorithm.tuple_mem_cast_iff (familyArity Γ) (familyTable Γ)
      h.symm (assignment ∘ c.scope)
    simp only [familyTable, Finset.mem_filter, Finset.mem_univ, true_and] at ht
    simp only [List.not_mem_nil, IsEmpty.forall_iff, List.mem_singleton, forall_eq, forall_true_iff, true_and]
    change (assignment ∘ c.scope) ∈ familyTable Γ (finSumFinEquiv.symm c.symbol) ↔ _
    exact ht.symm

def originalConstraints (constraints : List (Constraint (language Γ) X)) : List (Constraint Γ X) :=
  constraints.flatMap (fun c => (parts c).1)

def edges (constraints : List (Constraint (language Γ) X)) : List (X × X) :=
  constraints.flatMap (fun c => (parts c).2)

def splitInstance (P : Instance (language Γ) X) : EqualityInstance Γ X :=
  ⟨⟨originalConstraints P.constraints⟩, edges P.constraints⟩

theorem solutions_iff (P : Instance (language Γ) X) (assignment : X → D) :
    assignment ∈ P.Solutions ↔ assignment ∈ (splitInstance P).Solutions := by
  constructor
  · intro h
    constructor
    · intro c hc
      obtain ⟨source, hs, hc⟩ := List.mem_flatMap.mp hc
      exact ((parts_correct source assignment).mp (h source hs)).1 c hc
    · intro edge he
      obtain ⟨source, hs, he⟩ := List.mem_flatMap.mp he
      exact ((parts_correct source assignment).mp (h source hs)).2 edge he
  · rintro ⟨hbase, he⟩ c hc
    apply (parts_correct c assignment).mpr
    constructor
    · intro c₀ hc₀
      exact hbase c₀ (List.mem_flatMap.mpr ⟨c, hc, hc₀⟩)
    · intro edge hedge
      exact he edge (List.mem_flatMap.mpr ⟨c, hc, hedge⟩)

def eliminateInput {s : ℕ} (q : Input (language Γ) s) : Input Γ 0 where
  declarations := q.declarations
  constraints := (splitInstance q.instance).eliminate.constraints
  polynomial := ⟨[]⟩

theorem eliminateInput_satisfiable_iff {s : ℕ} (q : Input (language Γ) s) :
    (eliminateInput q).instance.Solutions.Nonempty ↔ q.instance.Solutions.Nonempty := by
  rw [show (eliminateInput q).instance = (splitInstance q.instance).eliminate from rfl,
    EqualityInstance.eliminate_satisfiable_iff]
  exact ⟨fun ⟨assignment, h⟩ => ⟨assignment, (solutions_iff q.instance assignment).mpr h⟩,
    fun ⟨assignment, h⟩ => ⟨assignment, (solutions_iff q.instance assignment).mp h⟩⟩

end ImpDichotomy.Reduction.EqualitySource
