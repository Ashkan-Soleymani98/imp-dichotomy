import ImpDichotomy.CSP.CrucialConnectedness

/-!
# Actual expanded coverings compose

A weakened copied constraint has scope inside one intermediate constraint.
If that intermediate constraint has distinct original parents, injectivity
and weakening compose.  If it has one original parent, all new parents
coincide and its actual reflexive predicate survives weakening.  The
proof includes nullary constraints and uses no nonemptiness assumption or
abstract covering-composition principle.
-/

namespace ImpDichotomy.CSP.Heterogeneous

variable {X Y Z : Type} {A : X → Type} {m l r : ℕ}
    {P : System X A m} {parent : Y → X} {Q : System Y (fun y => A (parent y)) l}
    {ancestor : Z → Y} {R : System Z (fun z => A (parent (ancestor z))) r}

/-- Source 6.3, closure of actual expanded coverings under composition.
The resulting parent map is the literal composite of the two given maps. -/
theorem ExpandedCovering.trans (hPQ : ExpandedCovering P parent Q)
    (hQR : ExpandedCovering Q ancestor R) :
    ExpandedCovering P (fun z => parent (ancestor z)) R := by
  constructor
  intro j
  rcases hQR.constraint j with ⟨hinjR, t, hRT⟩ | ⟨hsameR, hrefR⟩
  · rcases hPQ.constraint t with ⟨hinjQ, s, hQP⟩ | ⟨hsameQ, hrefQ⟩
    · refine Or.inl ⟨?_, s, ?_, ?_⟩
      · intro i i' hii'
        obtain ⟨u, hu⟩ := hRT.1 (show ancestor ((R.constraint j).scope i) ∈
          (Constraint.pushForward (A := fun y => A (parent y)) ancestor (R.constraint j)).scopeVariables from ⟨i, rfl⟩)
        obtain ⟨v, hv⟩ := hRT.1 (show ancestor ((R.constraint j).scope i') ∈
          (Constraint.pushForward (A := fun y => A (parent y)) ancestor (R.constraint j)).scopeVariables from ⟨i', rfl⟩)
        have hpuv : parent ((Q.constraint t).scope u) = parent ((Q.constraint t).scope v) :=
          (congrArg parent hu).trans (hii'.trans (congrArg parent hv).symm)
        have huv := hinjQ hpuv
        exact hinjR (hu.symm.trans ((congrArg (Q.constraint t).scope huv).trans hv))
      · rintro x ⟨i, hi⟩
        obtain ⟨u, hu⟩ := hRT.1 (show ancestor ((R.constraint j).scope i) ∈
          (Constraint.pushForward (A := fun y => A (parent y)) ancestor (R.constraint j)).scopeVariables from ⟨i, rfl⟩)
        have hmem := hQP.1 (show parent ((Q.constraint t).scope u) ∈
          ((Q.constraint t).pushForward parent).scopeVariables from ⟨u, rfl⟩)
        have heq : parent ((Q.constraint t).scope u) = x := (congrArg parent hu).trans hi
        exact heq ▸ hmem
      · intro a ha
        exact @hRT.2 (fun y => a (parent y)) (@hQP.2 a ha)
    · refine Or.inr ⟨?_, ?_⟩
      · intro i i'
        obtain ⟨u, hu⟩ := hRT.1 (show ancestor ((R.constraint j).scope i) ∈
          (Constraint.pushForward (A := fun y => A (parent y)) ancestor (R.constraint j)).scopeVariables from ⟨i, rfl⟩)
        obtain ⟨v, hv⟩ := hRT.1 (show ancestor ((R.constraint j).scope i') ∈
          (Constraint.pushForward (A := fun y => A (parent y)) ancestor (R.constraint j)).scopeVariables from ⟨i', rfl⟩)
        exact (congrArg parent hu).symm.trans ((hsameQ u v).trans (congrArg parent hv))
      · intro a
        exact @hRT.2 (fun y => a (parent y)) (hrefQ a)
  · exact Or.inr ⟨fun i i' => congrArg parent (hsameR i i'),
      fun a => hrefR (fun y => a (parent y))⟩

end ImpDichotomy.CSP.Heterogeneous
