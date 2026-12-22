import ImpDichotomy.CSP.SplitCongruenceTables

/-! # Injective scopes of the actual split system -/

namespace ImpDichotomy.CSP.Heterogeneous

variable {X : Type} [DecidableEq X] {A : X → Type} {m k : ℕ}

namespace SplitVariable

theorem rename_injective (x : X) (side : Fin 2) : Function.Injective (rename x side) := by
  intro y z hyz
  have h := congrArg (parent x) hyz
  simpa only [parent_rename] using h

theorem system_scope_injective (P : System X A m) (x : X) (side : Fin m → Fin 2)
    (pairs : List (Set (A x × A x)))
    (hinj : ∀ j,Function.Injective (P.constraint j).scope) :
    ∀ j,Function.Injective ((system P x side pairs).constraint j).scope := by
  intro j
  refine Fin.addCases (fun q => ?_) (fun q => ?_) j
  · rw [system_constraint_original]
    exact (rename_injective x (side q)).comp (hinj q)
  · rw [system_constraint_pair]
    exact Sum.inl_injective

end SplitVariable

namespace ForkData

variable {P : System X A m} [∀ j,DecidableEq (P.constraint j).Index]
    {w : ∀ x,(Fin k → A x) → A x} (F : ForkData P w) [∀ x,Finite (A x)]

theorem splitSystem_scope_injective {x : X} (p q : OccurrenceAt P x)
    (hinj : ∀ j,Function.Injective (P.constraint j).scope) :
    ∀ j,Function.Injective ((F.splitSystem p q).constraint j).scope :=
  SplitVariable.system_scope_injective P x _ _ hinj

end ForkData
end ImpDichotomy.CSP.Heterogeneous
