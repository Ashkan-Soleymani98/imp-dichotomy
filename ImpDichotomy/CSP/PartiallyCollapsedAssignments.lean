import ImpDichotomy.CSP.CollapsedAuxiliaryScopes

/-!
# Collapsing actual prime and auxiliary copies while retaining double primes

Old names and double-prime names retain their supplied values. Prime and
auxiliary names use their old parent's value. The actual scope theorem
shows that every internal-touching prefix constraint sees exactly the
collapsed component solution. All copied component tables retain that
solution as well, including copied constraints without an internal name.
-/

namespace ImpDichotomy.CSP.Heterogeneous.ForkData.DoubleCopy

open Algebra Relations

variable {X : Type} {A : X → Type} {m k : ℕ} [Fintype X] [DecidableEq X]
  {P : System X A m} [∀ q, DecidableEq (P.constraint q).Index]
  {w : ∀ x, (Fin k → A x) → A x} (F : ForkData P w) [∀ x, Finite (A x)]

noncomputable def partiallyCollapsedAssignment (root : Fin m)
    (a : ∀ y, A (parent F root y)) : ∀ y, A (parent F root y)
  | .inl x => a (.inl x)
  | .inr (.inl (side, x)) => if side = 0 then a (.inl x.val) else a (.inr (.inl (side, x)))
  | .inr (.inr j) => a (.inl ((F.outsideRecords root).get j).1.val)

omit [DecidableEq X] in
theorem partiallyCollapsed_eq_parent (root : Fin m) (a : ∀ y, A (parent F root y))
    (y : Variable F root) (hy : ¬DoublePrimeName F root y) :
    partiallyCollapsedAssignment F root a y = oldRead F root a (parent F root y) := by
  cases y with
  | inl x => rfl
  | inr y =>
      cases y with
      | inr j => rfl
      | inl sx =>
          rcases sx with ⟨side,x⟩
          fin_cases side
          · rfl
          · exact (hy rfl).elim

theorem partiallyCollapsed_internal_clause (root : Fin m) (hk : 0 < k)
    (hcycle : P.IsPathCycleConsistent) (tables : Tables F root)
    (htables : ∀ s, (P.constraint ((F.componentList root).get s)).relation ⊆ tables s)
    (a : ∀ y, A (parent F root y)) (ha : oldRead F root a ∈ (F.componentSystem root).Solutions)
    (c : Constraint (Variable F root) (fun y => A (parent F root y)))
    (hc : c ∈ constraints F root hk hcycle tables)
    (htouch : ∃ q : c.Index, InternalName F root (.inl (c.scope q))) :
    c.Satisfies (partiallyCollapsedAssignment F root a) := by
  have heq : (fun q => partiallyCollapsedAssignment F root a (c.scope q)) =
      (fun q => oldRead F root a (parent F root (c.scope q))) := by
    funext q
    exact partiallyCollapsed_eq_parent F root a _
      (internal_prefix_scope_not_doublePrime F root hk hcycle tables c hc htouch q)
  change (fun q => partiallyCollapsedAssignment F root a (c.scope q)) ∈ c.relation
  rw [heq]
  exact internal_prefix_clause_pullback F root hk hcycle tables htables (oldRead F root a) ha c hc htouch

theorem partiallyCollapsed_copied_clause (root : Fin m) (tables : Tables F root)
    (htables : ∀ s, (P.constraint ((F.componentList root).get s)).relation ⊆ tables s)
    (a : ∀ y, A (parent F root y)) (ha : oldRead F root a ∈ (F.componentSystem root).Solutions)
    (s : Fin (F.componentList root).length) :
    (copiedConstraint F root tables s).Satisfies (partiallyCollapsedAssignment F root a) := by
  have heq : (fun q => partiallyCollapsedAssignment F root a ((copiedConstraint F root tables s).scope q)) =
      (fun q => oldRead F root a (parent F root ((copiedConstraint F root tables s).scope q))) := by
    funext q
    exact partiallyCollapsed_eq_parent F root a _ (rename_zero_not_doublePrime F root _)
  change (fun q => partiallyCollapsedAssignment F root a ((copiedConstraint F root tables s).scope q)) ∈ _
  rw [heq]
  exact copied_pullback_component_solution F root tables htables (oldRead F root a) ha s

omit [DecidableEq X] in
theorem partiallyCollapsed_domains (root : Fin m) (a : ∀ y, A (parent F root y))
    (D : ∀ x, Set (A x)) (ha : ∀ y, a y ∈ D (parent F root y)) :
    ∀ y, partiallyCollapsedAssignment F root a y ∈ D (parent F root y) := by
  intro y
  cases y with
  | inl x => exact ha (.inl x)
  | inr y =>
      cases y with
      | inr j => exact ha (.inl ((F.outsideRecords root).get j).1.val)
      | inl sx =>
          rcases sx with ⟨side,x⟩
          change (if side = 0 then a (.inl x.val) else a (.inr (.inl (side,x)))) ∈ D x.val
          split_ifs
          · exact ha (.inl x.val)
          · exact ha (.inr (.inl (side,x)))

end ImpDichotomy.CSP.Heterogeneous.ForkData.DoubleCopy
