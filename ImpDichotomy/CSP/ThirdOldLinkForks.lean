import ImpDichotomy.CSP.ThirdUnchangedForks

/-! # Actual binary T3 link forks at the old selected name -/

namespace ImpDichotomy.CSP.Heterogeneous.ComponentCopy

open Algebra Relations

variable {X : Type} {A : X → Type} [DecidableEq X] [∀ x,Nonempty (A x)]

theorem linkConstraint_subset_semanticFork_old
    (selected : Finset X) (x : selected) (R : Set (A x.val × A x.val))
    (hrefl : ∀ a,(a,a)∈R) (hsymm : ∀ a b,(a,b)∈R → (b,a)∈R) :
    R⊆(linkConstraint selected ⟨x,R⟩).semanticFork (.inl x.val) := by
  let c := linkConstraint selected (⟨x,R⟩ : Link (A := A) selected)
  letI : DecidableEq c.Index := inferInstanceAs (DecidableEq (Fin 2))
  have hinj : Function.Injective c.scope := by
    intro i j h
    fin_cases i <;> fin_cases j <;> first | rfl | cases h
  change R⊆c.semanticFork (c.scope (0 : Fin 2))
  rw [←c.coordinateFork_eq_semanticFork hinj (0 : Fin 2)]
  rintro ⟨a,b⟩ hab
  let e (q : Fin 2) : parent selected (c.scope q)=x.val := by fin_cases q <;> rfl
  let row (q : Fin 2) : A (parent selected (c.scope q)) := castValue (e q).symm (![a,a] q)
  refine ⟨row,?_,?_,?_⟩
  · simpa [row,e] using hrefl a
  · simp [row,e]
  · change ((Function.update row 0 b) 0,(Function.update row 0 b) 1)∈R
    simpa [row,e] using hsymm a b hab

end ImpDichotomy.CSP.Heterogeneous.ComponentCopy

namespace ImpDichotomy.CSP.Heterogeneous.ForkData

open Algebra Relations

variable {X : Type} {A : X → Type} {n k : ℕ} [DecidableEq X] [∀ x,Nonempty (A x)]
  {w : ∀ x,(Fin k → A x) → A x} (selected : Finset X)
  {Q : System (ComponentCopy.Variable selected) (fun y => A (ComponentCopy.parent selected y)) n}
  [∀ j,DecidableEq (Q.constraint j).Index]
  (G : ForkData Q (fun y => w (ComponentCopy.parent selected y)))

theorem third_old_link_subset_congruence
    (x : selected) (u : OccurrenceAt Q (.inl x.val))
    (hinjQ : Function.Injective (Q.constraint u.val.constraint).scope)
    (R : Set (A x.val × A x.val)) (hrefl : ∀ a,(a,a)∈R)
    (hsymm : ∀ a b,(a,b)∈R → (b,a)∈R)
    (hweak : (Q.constraint u.val.constraint).WeakerOrEquivalent (ComponentCopy.linkConstraint selected ⟨x,R⟩)) :
    R⊆congruencePairs (G.congruenceAt u) := by
  rintro ⟨a,b⟩ hab
  apply (G.congruenceAt_iff_semanticFork u hinjQ a b).mpr
  exact Constraint.semanticFork_mono hweak.2 (.inl x.val)
    (ComponentCopy.linkConstraint_subset_semanticFork_old selected x R hrefl hsymm hab)

end ImpDichotomy.CSP.Heterogeneous.ForkData
