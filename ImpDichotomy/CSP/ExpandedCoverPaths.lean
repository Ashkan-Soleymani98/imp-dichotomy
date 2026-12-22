import ImpDichotomy.CSP.CrucialOccurrences

/-!
# Actual path lifting for expanded coverings

Each distinct-parent weakened constraint has a concrete source-constraint
path skeleton.  Its support is contained in the weakened step, using an
actual global extension of the source tuple.  Reflexive same-parent
constraints use an equality transport.  Induction constructs a source
skeleton for every path, proving the cycle-consistency part of source 6.1
for normalized original scopes without a path-lifting premise.
-/

namespace ImpDichotomy.CSP.Heterogeneous

variable {X Y : Type} {A : X → Type} {m l : ℕ} {P : System X A m}
    {parent : Y → X} {Q : System Y (fun y => A (parent y)) l}

namespace ExpandedCovering

theorem weakened_step_source_path [∀ x, Nonempty (A x)]
    (j : Fin l) (r : Fin m)
    (hinj : Function.Injective (P.constraint r).scope)
    (hweak : ((Q.constraint j).pushForward parent).WeakerOrEquivalent (P.constraint r))
    (i i' : (Q.constraint j).Index) :
    ∃ path : ConstraintPath P (parent ((Q.constraint j).scope i)) (parent ((Q.constraint j).scope i')),
      path.relation ⊆ (ConstraintPath.step (P := Q.pushForward parent) j i i').relation := by
  classical
  obtain ⟨u, hu⟩ := hweak.1 (show parent ((Q.constraint j).scope i) ∈
    ((Q.constraint j).pushForward parent).scopeVariables from ⟨i, rfl⟩)
  obtain ⟨v, hv⟩ := hweak.1 (show parent ((Q.constraint j).scope i') ∈
    ((Q.constraint j).pushForward parent).scopeVariables from ⟨i', rfl⟩)
  refine ⟨(ConstraintPath.transport (P := P) hu.symm).append
    ((ConstraintPath.step r u v).append (.transport hv)), ?_⟩
  rintro ⟨a, b⟩ ⟨a₀, ha₀, b₀, ⟨t, ht, _, htu, htv⟩, hb₀⟩
  obtain ⟨g, hg⟩ := (P.constraint r).exists_assignment_realizing hinj t
  have hgSource : (P.constraint r).Satisfies g := by
    change (fun z => g ((P.constraint r).scope z)) ∈ (P.constraint r).relation
    rwa [funext hg]
  have hgWeak := hweak.2 hgSource
  have hga : g (parent ((Q.constraint j).scope i)) = a := by
    have hc := (castValue_assignment hu g).symm
    rw [hg u, htu, ← ha₀, castValue_symm_right] at hc
    exact hc
  have hgb : g (parent ((Q.constraint j).scope i')) = b := by
    have hc := (castValue_assignment hv g).symm
    rw [hg v, htv] at hc
    exact hc.trans hb₀
  refine ⟨fun z => g (parent ((Q.constraint j).scope z)), hgWeak, ?_, hga, hgb⟩
  intro z z' h
  exact castValue_assignment h g

theorem reflexive_step_source_path [∀ x, Nonempty (A x)]
    (j : Fin l)
    (hsame : ∀ i i' : (Q.constraint j).Index,
      parent ((Q.constraint j).scope i) = parent ((Q.constraint j).scope i'))
    (href : ∀ a : ∀ x, A x, ((Q.constraint j).pushForward parent).Satisfies a)
    (i i' : (Q.constraint j).Index) :
    ∃ path : ConstraintPath P (parent ((Q.constraint j).scope i)) (parent ((Q.constraint j).scope i')),
      path.relation ⊆ (ConstraintPath.step (P := Q.pushForward parent) j i i').relation := by
  classical
  refine ⟨.transport (hsame i i'), ?_⟩
  rintro ⟨a, b⟩ hab
  let g : ∀ x, A x := Function.update (fun x => Classical.choice (inferInstance : Nonempty (A x)))
    (parent ((Q.constraint j).scope i)) a
  have hga : g (parent ((Q.constraint j).scope i)) = a := Function.update_self _ _ _
  have hgb : g (parent ((Q.constraint j).scope i')) = b := by
    have hc := (castValue_assignment (hsame i i') g).symm
    rw [hga] at hc
    exact hc.trans hab
  refine ⟨fun z => g (parent ((Q.constraint j).scope z)), href g, ?_, hga, hgb⟩
  intro z z' h
  exact castValue_assignment h g

/-- All choices of source indices and tuple extensions are constructed in
the proof from the actual weakening data. -/
theorem exists_source_path [∀ x, Nonempty (A x)]
    (hcover : ExpandedCovering P parent Q)
    (hinj : ∀ r : Fin m, Function.Injective (P.constraint r).scope)
    {x y : X} (path : ConstraintPath (Q.pushForward parent) x y) :
    ∃ source : ConstraintPath P x y, source.relation ⊆ path.relation := by
  induction path with
  | nil x => exact ⟨.nil x, Set.Subset.refl _⟩
  | transport e => exact ⟨.transport e, Set.Subset.refl _⟩
  | step j i i' =>
      rcases hcover.constraint j with ⟨_, r, hweak⟩ | ⟨hsame, href⟩
      · exact weakened_step_source_path j r (hinj r) hweak i i'
      · exact reflexive_step_source_path j hsame href i i'
  | append p q ihp ihq =>
      obtain ⟨sp, hsp⟩ := ihp
      obtain ⟨sq, hsq⟩ := ihq
      refine ⟨sp.append sq, ?_⟩
      rintro ⟨a, c⟩ ⟨b, hab, hbc⟩
      exact ⟨b, hsp (show (a, b) ∈ sp.relation from hab),
        hsq (show (b, c) ∈ sq.relation from hbc)⟩

/-- Source 6.1, actual path-cycle-consistency assertion after identifying
all copied variables with their parents. -/
theorem pushForward_cycle [∀ x, Nonempty (A x)]
    (hcover : ExpandedCovering P parent Q)
    (hinj : ∀ r : Fin m, Function.Injective (P.constraint r).scope)
    (hcycle : P.IsPathCycleConsistent) : (Q.pushForward parent).IsPathCycleConsistent := by
  intro x a path
  obtain ⟨source, hsource⟩ := hcover.exists_source_path hinj path
  exact hsource (show (a, a) ∈ source.relation from hcycle x a source)

end ExpandedCovering
end ImpDichotomy.CSP.Heterogeneous
