import ImpDichotomy.Reduction.PPSubstitution
import ImpDichotomy.Algorithm.NumberedEqualities
import ImpDichotomy.Complexity.Syntax

/-! # Exact numbered fresh-copy pp substitution

The order is per source constraint: its child atoms, then its boundary
equalities. A concrete sum/sigma equivalence numbers exactly the allocated
variables by consecutive blocks; there are no spare variable slots.
-/

namespace ImpDichotomy.Reduction.PPSubstitution

open Complexity Algorithm.NumberedEqualities

variable {D X : Type} [Fintype D] {Γ Δ : Language D}

def copyEqualityInstance (gadgets : Gadgets Γ Δ) (P : Instance Δ X) (i : Fin P.constraints.length) :
    EqualityInstance Γ (Variables gadgets P) :=
  ⟨⟨copyConstraints gadgets P i⟩, boundaryEdges gadgets P i⟩

noncomputable def interleaved (gadgets : Gadgets Γ Δ) (P : Instance Δ X) :
    Instance (language Γ) (Variables gadgets P) :=
  ⟨(List.finRange P.constraints.length).flatMap
    (fun i => (ofEqualityInstance (copyEqualityInstance gadgets P i)).constraints)⟩

theorem interleaved_solutions (gadgets : Gadgets Γ Δ) (P : Instance Δ X)
    (assignment : Variables gadgets P → D) :
    assignment ∈ (interleaved gadgets P).Solutions ↔ assignment ∈ (expanded gadgets P).Solutions := by
  have hcopies : assignment ∈ (interleaved gadgets P).Solutions ↔
      ∀ i : Fin P.constraints.length, assignment ∈ (copyEqualityInstance gadgets P i).Solutions := by
    constructor
    · intro h i
      apply (ofEqualityInstance_solutions _ _).mp
      intro c hc
      exact h c (List.mem_flatMap.mpr ⟨i, List.mem_finRange i, hc⟩)
    · intro h c hc
      obtain ⟨i, _, hi⟩ := List.mem_flatMap.mp hc
      exact (ofEqualityInstance_solutions _ _).mpr (h i) c hi
  rw [hcopies]
  constructor
  · intro h
    constructor
    · intro c hc
      obtain ⟨i, _, hi⟩ := List.mem_flatMap.mp hc
      exact (h i).1 c hi
    · intro edge he
      obtain ⟨i, _, hi⟩ := List.mem_flatMap.mp he
      exact (h i).2 edge hi
  · intro h i
    constructor
    · intro c hc
      exact h.1 c (List.mem_flatMap.mpr ⟨i, List.mem_finRange i, hc⟩)
    · intro edge he
      exact h.2 edge (List.mem_flatMap.mpr ⟨i, List.mem_finRange i, he⟩)

def declarations (gadgets : Gadgets Γ Δ) {s : ℕ} (q : Input Δ s) : List Unit :=
  q.declarations ++ q.constraints.flatMap (fun c => List.replicate (gadgets c.symbol).variableCount ())

theorem sum_map_get {A : Type} (xs : List A) (f : A → ℕ) :
    (xs.map f).sum = ∑ i : Fin xs.length, f (xs.get i) := by
  rw [Fin.sum_univ_def]
  simpa only [List.map_map, Function.comp_def] using
    congrArg (fun ys : List A => (ys.map f).sum) (List.finRange_map_get xs).symm

theorem declarations_length (gadgets : Gadgets Γ Δ) {s : ℕ} (q : Input Δ s) :
    (declarations gadgets q).length = q.declarations.length +
      ∑ i : Fin q.constraints.length, (gadgets (q.constraints.get i).symbol).variableCount := by
  simp only [declarations, List.length_append, List.length_flatMap, List.length_replicate]
  rw [sum_map_get]

def numbering (gadgets : Gadgets Γ Δ) {s : ℕ} (q : Input Δ s) :
    Variables gadgets q.instance ≃ Fin (declarations gadgets q).length :=
  ((Equiv.sumCongr (Equiv.refl _) finSigmaFinEquiv).trans finSumFinEquiv).trans
    (finCongr (declarations_length gadgets q).symm)

@[simp] theorem numbering_original (gadgets : Gadgets Γ Δ) {s : ℕ} (q : Input Δ s)
    (x : Fin q.declarations.length) : (numbering gadgets q (Sum.inl x)).val = x.val := rfl

theorem numbering_copy (gadgets : Gadgets Γ Δ) {s : ℕ} (q : Input Δ s)
    (i : Fin q.constraints.length) (x : Fin (gadgets (q.constraints.get i).symbol).variableCount) :
    (numbering gadgets q (copyVariable gadgets q.instance i x)).val = q.declarations.length +
      (∑ j : Fin i.val, (gadgets (q.constraints.get (Fin.castLE i.isLt.le j)).symbol).variableCount) + x.val := by
  change q.declarations.length +
    (finSigmaFinEquiv (n := fun j : Fin q.constraints.length =>
      (gadgets (q.constraints.get j).symbol).variableCount) ⟨i, x⟩).val = _
  rw [finSigmaFinEquiv_apply]
  simp only [Nat.add_assoc]

noncomputable def input (gadgets : Gadgets Γ Δ) {s : ℕ} (q : Input Δ s) : Input (language Γ) 0 where
  declarations := declarations gadgets q
  constraints := ((interleaved gadgets q.instance).renameVariables (numbering gadgets q)).constraints
  polynomial := ⟨[]⟩

theorem input_satisfiable_iff (gadgets : Gadgets Γ Δ)
    (hdef : ∀ r, (gadgets r).relation = (Δ.table r : Set (Fin (Δ.arity r) → D)))
    {s : ℕ} (q : Input Δ s) :
    (input gadgets q).instance.Solutions.Nonempty ↔ q.instance.Solutions.Nonempty := by
  have hrename : (input gadgets q).instance.Solutions.Nonempty ↔
      (interleaved gadgets q.instance).Solutions.Nonempty := by
    constructor
    · rintro ⟨assignment, h⟩
      exact ⟨assignment ∘ numbering gadgets q,
        ((interleaved gadgets q.instance).mem_solutions_renameVariables _ _).mp h⟩
    · rintro ⟨assignment, h⟩
      refine ⟨assignment ∘ (numbering gadgets q).symm, ?_⟩
      apply ((interleaved gadgets q.instance).mem_solutions_renameVariables _ _).mpr
      have heq : (assignment ∘ (numbering gadgets q).symm) ∘ numbering gadgets q = assignment := by
        funext x
        exact congrArg assignment ((numbering gadgets q).symm_apply_apply x)
      rw [heq]
      exact h
  rw [hrename, ← satisfiable_iff gadgets hdef q.instance]
  exact ⟨fun ⟨assignment, h⟩ => ⟨assignment, (interleaved_solutions gadgets q.instance assignment).mp h⟩,
    fun ⟨assignment, h⟩ => ⟨assignment, (interleaved_solutions gadgets q.instance assignment).mpr h⟩⟩

end ImpDichotomy.Reduction.PPSubstitution
