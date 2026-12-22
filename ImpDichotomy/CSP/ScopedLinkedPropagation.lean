import ImpDichotomy.CSP.ScopedIncidencePaths
import ImpDichotomy.CSP.ScopedNativeSupports
import ImpDichotomy.CSP.ScopedNormalization

/-!
# A universal occurring value component propagates across a nonfragmented instance

An actual incidence path leads to the chosen occurring variable. Its
forward-reverse loop and native cycle consistency produce supports from
each requested endpoint value. The universal value component at the
chosen variable joins them, and path reversal returns to the original
variable. No parent-occurrence or additional value-path premise is needed.
-/

namespace ImpDichotomy.CSP.ScopedInstance

open Algebra AlgebraicReductions Heterogeneous

variable {n : ℕ} {D : Type} [DecidableEq D] {r : ℕ} {w : (Fin r → D) → D}

theorem linked_of_one_occurring_universal
    (U : ScopedInstance (Fin n) D) (A : ClosedDomains (X := Fin n) w)
    (hdom : ∀ z ∈ U.vars, A.domains z = U.domains z)
    (hnf : ¬U.IsFragmented) (hcycle : (U.domainSystem A).IsPathCycleConsistent)
    (x : U.vars) (hx : U.Occurs x.val)
    (hloop : ∀ a ∈ U.domains x.val, ∀ b ∈ U.domains x.val,
      U.ValueConnected (x.val, a) (x.val, b)) : U.IsLinked := by
  intro y hy a ha b hb
  have hyVars : y ∈ U.vars := by obtain ⟨c, hc, hyc⟩ := hy; exact U.scopes_subset c hc hyc
  let y' : U.vars := ⟨y, hyVars⟩
  obtain ⟨path⟩ := U.native_path_of_not_fragmented A hnf (x := y') (y := x) hy hx
  let a' : (A.domains y : Set D) := ⟨a, (hdom y hyVars).symm ▸ ha⟩
  let b' : (A.domains y : Set D) := ⟨b, (hdom y hyVars).symm ▸ hb⟩
  obtain ⟨c, hac, _⟩ := hcycle y' a' (path.append path.reverse)
  obtain ⟨d, hbd, _⟩ := hcycle y' b' (path.append path.reverse)
  have hac' := (U.withDomains_valueConnected_iff A.domains hdom _ _).mp
    (U.native_linkedPairs_valueConnected A (a := a') (b := c) ⟨path, hac⟩)
  have hbd' := (U.withDomains_valueConnected_iff A.domains hdom _ _).mp
    (U.native_linkedPairs_valueConnected A (a := b') (b := d) ⟨path, hbd⟩)
  exact hac'.trans ((hloop c.val ((hdom x.val x.property) ▸ c.property)
    d.val ((hdom x.val x.property) ▸ d.property)).trans (U.valueConnected_symm hbd'))

end ImpDichotomy.CSP.ScopedInstance
