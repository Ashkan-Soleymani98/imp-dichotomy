import ImpDichotomy.CSP.CrucialInstances

/-! # The exact data on which the all-weaker conjunction depends -/

namespace ImpDichotomy.CSP.Heterogeneous.Constraint

variable {X : Type} {A : X→Type} {r : ℕ}

theorem weakerThan_congr_right {c d e : Constraint X A}
    (hs : d.scopeVariables=e.scopeVariables) (hp : d.predicate=e.predicate) :
    c.WeakerThan d ↔ c.WeakerThan e := by
  simp only [WeakerThan,WeakerOrEquivalent,hs,hp]

theorem allWeaker_congr {c d : Constraint X A}
    (hs : c.scopeVariables=d.scopeVariables) (hp : c.predicate=d.predicate)
    (w : ∀ x,(Fin r→A x)→A x) : c.allWeaker w=d.allWeaker w := by
  ext a
  simp only [allWeaker,Set.mem_setOf_eq,weakerThan_congr_right hs hp]

end ImpDichotomy.CSP.Heterogeneous.Constraint
