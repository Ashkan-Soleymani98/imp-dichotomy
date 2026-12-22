import ImpDichotomy.CSP.SystemConstraintSelections

/-! # Exact occurrence inclusion for literal native constraint selections -/

namespace ImpDichotomy.CSP.Heterogeneous

variable {X : Type} {A : X → Type} {m l k : ℕ} {P : System X A m}

def OccurrenceAt.includeSelection (indices : Fin l → Fin m) {x : X}
    (p : OccurrenceAt (P.selectConstraints indices) x) : OccurrenceAt P x :=
  ⟨⟨indices p.val.constraint, p.val.argument⟩, p.property⟩

theorem OccurrenceAt.exists_selected_preimage (indices : Fin l → Fin m) {x : X}
    (p : OccurrenceAt P x) (hp : p.val.constraint ∈ Set.range indices) :
    ∃ q : OccurrenceAt (P.selectConstraints indices) x, q.includeSelection indices = p := by
  obtain ⟨r, hr⟩ := hp
  rcases p with ⟨⟨j, i⟩, hvar⟩
  change indices r = j at hr
  subst j
  exact ⟨⟨⟨r, i⟩, hvar⟩, rfl⟩

variable [∀ j, DecidableEq (P.constraint j).Index]
  {w : ∀ x, (Fin k → A x) → A x} (F : ForkData P w)

theorem ForkData.congruenceAt_includeSelection (indices : Fin l → Fin m) {x : X}
    (p : OccurrenceAt (P.selectConstraints indices) x) :
    (F.selectConstraints indices).congruenceAt p = F.congruenceAt (p.includeSelection indices) := rfl

end ImpDichotomy.CSP.Heterogeneous
