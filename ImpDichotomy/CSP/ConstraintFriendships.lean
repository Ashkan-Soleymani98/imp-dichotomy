import ImpDichotomy.CSP.ExpandedCoverComposition
import ImpDichotomy.CSP.SplitVariableSystems

/-!
# Actual constraint friendship and parent transport

Friendship is equality or co-occurrence in one actual constraint scope.
Both alternatives of an actual expanded covering transport friendship to
the parents.  The old name of the selected T2 variable is explicitly
absent, while every other original name is retained by its canonical
injection.  Nullaries introduce no co-occurrence edges.
-/

namespace ImpDichotomy.CSP.Heterogeneous

variable {X Y : Type} {A : X → Type} {m n : ℕ}

def System.Friends (P : System X A m) (x y : X) : Prop :=
  x = y ∨ ∃ j : Fin m, x ∈ (P.constraint j).scopeVariables ∧ y ∈ (P.constraint j).scopeVariables

theorem System.Friends.refl (P : System X A m) (x : X) : P.Friends x x := Or.inl rfl

theorem System.Friends.symm {P : System X A m} {x y : X} (h : P.Friends x y) : P.Friends y x := by
  rcases h with h | ⟨j, hx, hy⟩
  · exact Or.inl h.symm
  · exact Or.inr ⟨j, hy, hx⟩

theorem ExpandedCovering.friend_parents {P : System X A m} {parent : Y → X}
    {Q : System Y (fun y => A (parent y)) n} (hcover : ExpandedCovering P parent Q)
    {x y : Y} (hfriend : Q.Friends x y) : P.Friends (parent x) (parent y) := by
  rcases hfriend with hxy | ⟨j, ⟨i, hi⟩, ⟨i', hi'⟩⟩
  · exact Or.inl (congrArg parent hxy)
  · rcases hcover.constraint j with ⟨_, r, hweak⟩ | ⟨hsame, _⟩
    · exact Or.inr ⟨r, hweak.1 ⟨i, congrArg parent hi⟩, hweak.1 ⟨i', congrArg parent hi'⟩⟩
    · exact Or.inl ((congrArg parent hi).symm.trans ((hsame i i').trans (congrArg parent hi')))

namespace SplitVariable

variable [DecidableEq X]

def oldName (selected x : X) : Option (Variable selected) :=
  if h : x = selected then none else some (.inr ⟨x, h⟩)

theorem oldName_selected (selected : X) : oldName selected selected = none := by simp [oldName]

theorem oldName_other (selected x : X) (hx : x ≠ selected) :
    oldName selected x = some (.inr ⟨x, hx⟩) := by simp [oldName, hx]

/-- The parent of either new copy has no surviving old name, as used in
the T2 friendship clause of source9.12(3). -/
theorem oldName_parent_copy (selected : X) (side : Fin 2) :
    oldName selected (parent selected (.inl side)) = none := oldName_selected selected

end SplitVariable
end ImpDichotomy.CSP.Heterogeneous
