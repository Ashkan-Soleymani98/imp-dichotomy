import ImpDichotomy.CSP.StructuralChains

/-! # Length reindexing preserves the actual stages and kinds -/

namespace ImpDichotomy.CSP.AlgebraicReductions

open ScopedInstance

variable {D : Type} {r n m : ℕ} {w : (Fin r → D) → D}

def StructuralChain.castLength (S : StructuralChain w n) (h : n = m) : StructuralChain w m := h ▸ S

theorem StructuralChain.castLength_stages (S : StructuralChain w n) (h : n = m)
    (i : Fin (n + 1)) (j : Fin (m + 1)) (hij : i.val = j.val) :
    (S.castLength h).stages j = S.stages i := by
  cases h
  have heq : i = j := Fin.ext hij
  subst j
  rfl

theorem StructuralChain.castLength_kinds (S : StructuralChain w n) (h : n = m)
    (i : Fin n) (j : Fin m) (hij : i.val = j.val) :
    (S.castLength h).kinds j = S.kinds i := by
  cases h
  have heq : i = j := Fin.ext hij
  subst j
  rfl

end ImpDichotomy.CSP.AlgebraicReductions
