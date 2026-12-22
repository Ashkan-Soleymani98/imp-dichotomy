import ImpDichotomy.CSP.ComponentCopySystems
import ImpDichotomy.CSP.SplitVariableSystems

/-!
# Persistent fresh numeric names for the actual T2/T3 variable types

Old surviving variables keep their exact names. Fresh T2 names and T3
copies occupy a new finite interval above every old name. The literal
sum types prove injectivity, finite bounds and that every new child's
parent has an earlier name. This supplies the concrete naming layer for
the cover trace; it makes no statement about termination.
-/

namespace ImpDichotomy.CSP.Heterogeneous

structure FiniteVariableNames (X : Type) where
  name : X → ℕ
  injective : Function.Injective name
  bound : ℕ
  lt_bound : ∀ x,name x<bound

namespace FiniteVariableNames

variable {X : Type}

noncomputable def initial [Fintype X] : FiniteVariableNames X where
  name := fun x => (Fintype.equivFin X x).val
  injective := fun _ _ h => (Fintype.equivFin X).injective (Fin.ext h)
  bound := Fintype.card X
  lt_bound := fun x => (Fintype.equivFin X x).isLt

noncomputable def third (N : FiniteVariableNames X) (selected : Finset X) :
    FiniteVariableNames (ComponentCopy.Variable selected) where
  name := Sum.elim N.name (fun x => N.bound+(Fintype.equivFin selected x).val)
  injective := by
    intro a b h
    rcases a with a | a <;> rcases b with b | b
    · exact congrArg Sum.inl (N.injective h)
    · have ha := N.lt_bound a
      change N.name a=N.bound+(Fintype.equivFin selected b).val at h
      omega
    · have hb := N.lt_bound b
      change N.bound+(Fintype.equivFin selected a).val=N.name b at h
      omega
    · change N.bound+(Fintype.equivFin selected a).val=N.bound+(Fintype.equivFin selected b).val at h
      exact congrArg Sum.inr ((Fintype.equivFin selected).injective (Fin.ext (Nat.add_left_cancel h)))
  bound := N.bound+Fintype.card selected
  lt_bound := by
    rintro (x | x)
    · exact (N.lt_bound x).trans_le (Nat.le_add_right _ _)
    · exact Nat.add_lt_add_left (Fintype.equivFin selected x).isLt _

@[simp] theorem third_old (N : FiniteVariableNames X) (selected : Finset X) (x : X) :
    (N.third selected).name (.inl x)=N.name x := rfl

theorem third_fresh_ge_bound (N : FiniteVariableNames X) (selected : Finset X) (x : selected) :
    N.bound≤(N.third selected).name (.inr x) := Nat.le_add_right _ _

theorem third_parent_name_lt (N : FiniteVariableNames X) (selected : Finset X) (x : selected) :
    N.name x.val<(N.third selected).name (.inr x) :=
  (N.lt_bound x.val).trans_le (N.third_fresh_ge_bound selected x)

theorem third_name_lt_old_bound_iff (N : FiniteVariableNames X) (selected : Finset X)
    (y : ComponentCopy.Variable selected) :
    (N.third selected).name y<N.bound ↔ ∃ x,y=Sum.inl x := by
  rcases y with y | y
  · exact ⟨fun _ => ⟨y,rfl⟩,fun _ => N.lt_bound y⟩
  · constructor
    · intro h
      exact (not_lt_of_ge (N.third_fresh_ge_bound selected y) h).elim
    · rintro ⟨x,hx⟩
      cases hx

def split [DecidableEq X] (N : FiniteVariableNames X) (selected : X) :
    FiniteVariableNames (SplitVariable.Variable selected) where
  name := Sum.elim (fun i => N.bound+i.val) (fun x => N.name x.val)
  injective := by
    intro a b h
    rcases a with a | a <;> rcases b with b | b
    · exact congrArg Sum.inl (Fin.ext (Nat.add_left_cancel h))
    · have hb := N.lt_bound b.val
      change N.bound+a.val=N.name b.val at h
      omega
    · have ha := N.lt_bound a.val
      change N.name a.val=N.bound+b.val at h
      omega
    · exact congrArg Sum.inr (Subtype.ext (N.injective h))
  bound := N.bound+2
  lt_bound := by
    rintro (i | x)
    · exact Nat.add_lt_add_left i.isLt _
    · exact (N.lt_bound x.val).trans_le (Nat.le_add_right _ _)

@[simp] theorem split_old [DecidableEq X] (N : FiniteVariableNames X) (selected : X)
    (x : {x : X // x≠selected}) : (N.split selected).name (.inr x)=N.name x.val := rfl

theorem split_fresh_ge_bound [DecidableEq X] (N : FiniteVariableNames X) (selected : X) (i : Fin 2) :
    N.bound≤(N.split selected).name (.inl i) := Nat.le_add_right _ _

theorem split_parent_name_lt [DecidableEq X] (N : FiniteVariableNames X) (selected : X) (i : Fin 2) :
    N.name selected<(N.split selected).name (.inl i) :=
  (N.lt_bound selected).trans_le (N.split_fresh_ge_bound selected i)

theorem split_name_lt_old_bound_iff [DecidableEq X] (N : FiniteVariableNames X) (selected : X)
    (y : SplitVariable.Variable selected) :
    (N.split selected).name y<N.bound ↔ ∃ x,y=Sum.inr x := by
  rcases y with y | y
  · constructor
    · intro h
      exact (not_lt_of_ge (N.split_fresh_ge_bound selected y) h).elim
    · rintro ⟨x,hx⟩
      cases hx
  · exact ⟨fun _ => ⟨y,rfl⟩,fun _ => N.lt_bound y.val⟩

end FiniteVariableNames
end ImpDichotomy.CSP.Heterogeneous
