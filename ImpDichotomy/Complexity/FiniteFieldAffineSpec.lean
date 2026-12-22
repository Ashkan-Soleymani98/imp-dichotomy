import ImpDichotomy.Complexity.FiniteFieldBasisCorrectness

/-! # A reusable exact specification of encoded finite-field affine output -/

namespace ImpDichotomy.Complexity.FiniteFieldBasisMachine

open FiniteFieldRowMachine FiniteFieldPinMachine CSP.FiniteFieldColumnElimination

variable {F : Type} [Field F] [Fintype F] [DecidableEq F] {n : ℕ}

def AffineOutputSpec (rows : List (Equation F n))
    (result : (Bool × List F) × List (ℕ × List F)) : Prop :=
  ∃ (indices : List (Fin n)) (directions : Fin n → Fin n → F),
    result.2=indices.map (fun j => (j.val,List.ofFn (directions j))) ∧ indices.Nodup ∧
    LinearIndependent F (fun i : Fin indices.length => directions (indices.get i)) ∧
    Submodule.span F (Set.range (fun i : Fin indices.length => directions (indices.get i)))=kernel rows ∧
    indices.length≤n ∧ (result.1.1=true ↔ Satisfiable rows) ∧
    (result.1.1=true → ∃ x : Fin n → F,result.1=(true,List.ofFn x) ∧
      solutionSet rows={y | y-x∈Submodule.span F (Set.range (fun i : Fin indices.length => directions (indices.get i)))})

theorem output_affine_spec (rows : List (Equation F n)) :
    AffineOutputSpec rows (output (List.replicate n (),rows.map canonical)) := by
  obtain ⟨hb,hli,hcount,hflag,hpoint⟩:=output_spec rows
  exact ⟨selectedIndices rows,direction rows,hb,selectedIndices_nodup rows,hli,(basis_linear_spec rows).2.1,hcount,hflag,hpoint⟩

end ImpDichotomy.Complexity.FiniteFieldBasisMachine
