import ImpDichotomy.CSP.ReductionStrategy

/-! # Actual suffix strategies with the corresponding initial instance -/

namespace ImpDichotomy.CSP.ScopedInstance.ReductionStrategy

variable {X D : Type} {r : ℕ} {w : (Fin r → D) → D} {P : ScopedInstance X D}

def suffix (S : ReductionStrategy P w) (k : ℕ) (hk : k ≤ S.length) :
    ReductionStrategy (P.withDomains (S.stages ⟨k, by omega⟩).domains) w where
  length := S.length - k
  stages := fun i => S.stages ⟨k + i.val, by omega⟩
  initial := rfl
  kinds := fun i => S.kinds ⟨k + i.val, by omega⟩
  step := fun i => S.step ⟨k + i.val, by omega⟩
  proper := fun i => S.proper ⟨k + i.val, by omega⟩
  oneConsistent := fun i => S.oneConsistent ⟨k + i.val, by omega⟩
  nonempty := fun i => S.nonempty ⟨k + i.val, by omega⟩
  nullary := S.nullary

@[simp] theorem suffix_length (S : ReductionStrategy P w) (k : ℕ) (hk : k ≤ S.length) :
    (S.suffix k hk).length = S.length - k := rfl

@[simp] theorem suffix_stage (S : ReductionStrategy P w) (k : ℕ) (hk : k ≤ S.length)
    (i : Fin ((S.suffix k hk).length + 1)) :
    (S.suffix k hk).stages i = S.stages ⟨k + i.val, by have := i.isLt; change i.val < S.length - k + 1 at this; omega⟩ := rfl

end ImpDichotomy.CSP.ScopedInstance.ReductionStrategy
