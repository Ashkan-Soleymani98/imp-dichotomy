import ImpDichotomy.Algebra.PairedTuples

/-! Every repeated-coordinate triple extends to a paired four-tuple. -/

namespace ImpDichotomy.Algebra.OperationClone

variable {D : Type}

theorem pairedTuple_extension {a : Fin 3 → D} (ha : ¬ Function.Injective a) :
    ∃ b ∈ pairedTuples D, Fin.init b = a := by
  classical
  by_cases h01 : a 0 = a 1
  · refine ⟨Fin.snoc a (a 2), mem_pairedTuples_of_pair01 ?_ ?_, Fin.init_snoc _ _⟩
    · exact h01
    · rfl
  by_cases h02 : a 0 = a 2
  · refine ⟨Fin.snoc a (a 1), mem_pairedTuples_of_pair02 ?_ ?_, Fin.init_snoc _ _⟩
    · exact h02
    · rfl
  have h12 : a 1 = a 2 := by
    by_contra hne
    apply ha
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all
  refine ⟨Fin.snoc a (a 0), mem_pairedTuples_of_pair03 ?_ ?_, Fin.init_snoc _ _⟩
  · rfl
  · exact h12

end ImpDichotomy.Algebra.OperationClone
