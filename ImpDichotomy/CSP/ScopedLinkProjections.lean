import ImpDichotomy.CSP.ScopedConstraintLinks

/-! # Exact table projections for arbitrary coded links of scoped constraints -/

namespace ImpDichotomy.CSP.ScopedInstance

open Algorithm

variable {n : ℕ} {D : Type} [DecidableEq D]

theorem codedLink_supports_iff (P : ScopedInstance (Fin n) D) (i : Fin P.constraints.length)
    (first last : Fin (P.codedLanguage.arity i)) {x y : P.vars}
    (hfirst : (P.codedConstraint i).scope first = x) (hlast : (P.codedConstraint i).scope last = y)
    (a b : D) :
    (⟨P.codedConstraint i, List.mem_ofFn.mpr ⟨i, rfl⟩, first, last, hfirst, hlast⟩ :
      ConstraintLink P.codedInstance x y).Supports P.codedDomains a b ↔
      (a, b) ∈ (P.constraints.get i).binaryProjection P.domains
        ((finiteScopeIndex (P.constraints.get i).scope).symm first)
        ((finiteScopeIndex (P.constraints.get i).scope).symm last) := by
  constructor
  · rintro ⟨u, hu, hadm, hua, hub⟩
    apply (ScopedConstraint.mem_binaryProjection _ P.domains _ _ a b).mpr
    refine ⟨fun q => u (finiteScopeIndex (P.constraints.get i).scope q),
      (P.mem_codedLanguage_table i u).mp hu, ?_, ?_, ?_⟩
    · intro q
      simpa only [codedDomains, codedConstraint, Equiv.symm_apply_apply] using
        hadm.1 (finiteScopeIndex (P.constraints.get i).scope q)
    · simpa only [Equiv.apply_symm_apply] using hua
    · simpa only [Equiv.apply_symm_apply] using hub
  · intro h
    obtain ⟨u, hu, hadm, hua, hub⟩ := (ScopedConstraint.mem_binaryProjection _ P.domains _ _ a b).mp h
    refine ⟨fun q => u ((finiteScopeIndex (P.constraints.get i).scope).symm q),
      Finset.mem_image.mpr ⟨u, hu, rfl⟩, ?_, hua, hub⟩
    constructor
    · intro q
      exact hadm _
    · intro q q' heq
      have hval := congrArg (fun z : P.vars => z.val) heq
      exact congrArg u (Subtype.ext hval)

end ImpDichotomy.CSP.ScopedInstance
