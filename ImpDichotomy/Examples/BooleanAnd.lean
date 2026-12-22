import ImpDichotomy.Algebra.CommutativeTaylor

/-! # Example 1.1 in Rafiey, Soleymani and Jaillet

The Boolean relation excludes only (1, 1). Coordinatewise AND preserves
the relation, and the minimum operation satisfies the Taylor identities.
-/

namespace ImpDichotomy.Examples.BooleanAnd

def language : Language (Fin 2) where
  relationCount := 1
  arity := fun _ => 2
  table := fun _ => {![0, 0], ![0, 1], ![1, 0]}

theorem example_1_1 : Preserves language binaryMinimum ∧
    IsTaylor (binaryMinimum (D := Fin 2)) := by
  refine ⟨?_, isTaylor_binaryMinimum⟩
  unfold Preserves
  decide

end ImpDichotomy.Examples.BooleanAnd
