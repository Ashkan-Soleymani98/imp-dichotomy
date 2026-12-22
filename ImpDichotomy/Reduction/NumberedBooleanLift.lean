import ImpDichotomy.Reduction.BooleanLiftInstances
import ImpDichotomy.Complexity.MachineBooleanBlocks

/-! # Exact consecutive column-block numbering of Boolean interpretations -/

namespace ImpDichotomy.Reduction.BooleanInterpretation

open Algebra Complexity

variable {D : Type} [Fintype D] {C : OperationClone D} {K n : ℕ}

noncomputable def orderedLift (W : BoundedBooleanCoding C K) (Δ : Language (Fin 2))
    (P : Instance Δ (Fin n)) : Instance (language W Δ) (Fin n × Column D) :=
  ⟨P.constraints.map (originalConstraint W Δ) ++ (List.finRange n).map (domainConstraint W Δ)⟩

theorem ordered_solutions_iff (W : BoundedBooleanCoding C K) (Δ : Language (Fin 2))
    (P : Instance Δ (Fin n)) (assignment : Fin n × Column D → D) :
    assignment ∈ (orderedLift W Δ P).Solutions ↔ assignment ∈ (liftInstance W Δ P).Solutions := by
  classical
  constructor
  · intro h c hc
    rcases List.mem_append.mp hc with ho | hd
    · exact h c (List.mem_append_left _ ho)
    · obtain ⟨x, _, rfl⟩ := List.mem_map.mp hd
      exact h _ (List.mem_append_right _ (List.mem_map.mpr ⟨x, List.mem_finRange x, rfl⟩))
  · intro h c hc
    rcases List.mem_append.mp hc with ho | hd
    · obtain ⟨original, horiginal, rfl⟩ := List.mem_map.mp ho
      exact h _ (original_mem W Δ P original horiginal)
    · obtain ⟨x, _, rfl⟩ := List.mem_map.mp hd
      exact h _ (domain_mem W Δ P x)

def dimension (D : Type) [Fintype D] : ℕ := Fintype.card (Column D)

noncomputable def numbering (declarations : List Unit) :
    (Fin declarations.length × Column D) ≃
      Fin (BooleanBlockMachine.declarations (dimension D) declarations).length :=
  ((Equiv.prodCongr (Equiv.refl _) (Fintype.equivFin (Column D))).trans finProdFinEquiv).trans
    (finCongr (BooleanBlockMachine.declarations_length (dimension D) declarations).symm)

theorem numbering_val (declarations : List Unit) (x : Fin declarations.length) (col : Column D) :
    (numbering (D := D) declarations (x, col)).val = x.val * dimension D + (Fintype.equivFin (Column D) col).val := by
  change (Fintype.equivFin (Column D) col).val + dimension D * x.val = _
  ac_rfl

noncomputable def input (W : BoundedBooleanCoding C K) (Δ : Language (Fin 2))
    {s : ℕ} (q : Input Δ s) : Input (language W Δ) 0 where
  declarations := BooleanBlockMachine.declarations (dimension D) q.declarations
  constraints := ((orderedLift W Δ q.instance).renameVariables (numbering q.declarations)).constraints
  polynomial := ⟨[]⟩

theorem input_satisfiable_iff (W : BoundedBooleanCoding C K) (Δ : Language (Fin 2))
    {s : ℕ} (q : Input Δ s) : (input W Δ q).instance.Solutions.Nonempty ↔ q.instance.Solutions.Nonempty := by
  have hrename : (input W Δ q).instance.Solutions.Nonempty ↔
      (orderedLift W Δ q.instance).Solutions.Nonempty := by
    constructor
    · rintro ⟨assignment, h⟩
      exact ⟨assignment ∘ numbering q.declarations,
        ((orderedLift W Δ q.instance).mem_solutions_renameVariables _ _).mp h⟩
    · rintro ⟨assignment, h⟩
      refine ⟨assignment ∘ (numbering q.declarations).symm, ?_⟩
      apply ((orderedLift W Δ q.instance).mem_solutions_renameVariables _ _).mpr
      have heq : (assignment ∘ (numbering (D := D) q.declarations).symm) ∘ numbering q.declarations = assignment := by
        funext x
        exact congrArg assignment ((numbering (D := D) q.declarations).symm_apply_apply x)
      rw [heq]
      exact h
  rw [hrename, ← satisfiable_iff W Δ q.instance]
  exact ⟨fun ⟨assignment, h⟩ => ⟨assignment, (ordered_solutions_iff W Δ q.instance assignment).mp h⟩,
    fun ⟨assignment, h⟩ => ⟨assignment, (ordered_solutions_iff W Δ q.instance assignment).mpr h⟩⟩

end ImpDichotomy.Reduction.BooleanInterpretation
