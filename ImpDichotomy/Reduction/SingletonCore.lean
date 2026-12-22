import ImpDichotomy.Reduction.Core
import ImpDichotomy.Algorithm.NumberedSingletons

/-! # The full singleton expansion is an actual core -/

namespace ImpDichotomy.Reduction

open Algorithm.NumberedSingletons

variable {D : Type} {k : ℕ}

theorem endomorphism_preserves_unary (Γ : Language D) (f : D → D) (hf : IsEndomorphism Γ f) :
    Preserves Γ (fun a : Fin 1 → D => f (a 0)) := by
  intro r rows hrows
  exact hf r (rows 0) (hrows 0)

theorem isCore_numbered_singletons (Γ : Language D) (enumeration : D ≃ Fin k) :
    IsCore (Algorithm.NumberedSingletons.language Γ enumeration) := by
  intro e
  have hid := ((preserves_language_iff Γ enumeration _).mp
    (endomorphism_preserves_unary _ e.val e.property)).2
  intro a b hab
  have ha : e.val a=a := hid a
  have hb : e.val b=b := hid b
  exact ha.symm.trans (hab.trans hb)

end ImpDichotomy.Reduction
