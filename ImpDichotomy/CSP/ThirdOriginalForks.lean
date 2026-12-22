import ImpDichotomy.CSP.ThirdCoveredForkGrowth
import ImpDichotomy.CSP.StableCoverSymmetry

/-!
# Old and binary-link congruences below fresh T3 coordinates

Scope inclusion identifies the actual parent occurrence of a weaker
copied original constraint. Exact semantic-fork readback places that
old congruence below the new one. A reflexive symmetric actual T3 link
table similarly lies in the new coordinate congruence, using its literal
two-coordinate fork witnesses. These are the remaining two table shapes
in the source-9.14 new-copy classification.
-/

namespace ImpDichotomy.CSP.Heterogeneous.ComponentCopy

open Algebra Relations

variable {X : Type} {A : X → Type} [DecidableEq X] [∀ x,Nonempty (A x)]

theorem linkConstraint_subset_semanticFork_copy
    (selected : Finset X) (x : selected) (R : Set (A x.val × A x.val))
    (hrefl : ∀ a,(a,a)∈R) (hsymm : ∀ a b,(a,b)∈R → (b,a)∈R) :
    R⊆(linkConstraint selected ⟨x,R⟩).semanticFork (.inr x) := by
  let c := linkConstraint selected (⟨x,R⟩ : Link (A := A) selected)
  letI : DecidableEq c.Index := inferInstanceAs (DecidableEq (Fin 2))
  have hinj : Function.Injective c.scope := by
    intro i j h
    fin_cases i <;> fin_cases j <;> first | rfl | cases h
  change R⊆c.semanticFork (c.scope (1 : Fin 2))
  rw [←c.coordinateFork_eq_semanticFork hinj (1 : Fin 2)]
  rintro ⟨a,b⟩ hab
  let e (q : Fin 2) : parent selected (c.scope q)=x.val := by fin_cases q <;> rfl
  let row (q : Fin 2) : A (parent selected (c.scope q)) := castValue (e q).symm (![b,a] q)
  refine ⟨row,?_,?_,?_⟩
  · change (row 0,row 1)∈R
    simpa only [row,e,castValue_refl,Matrix.cons_val_zero,Matrix.cons_val_one] using hsymm a b hab
  · simp [row,e]
  · change ((Function.update row 1 b) 0,(Function.update row 1 b) 1)∈R
    simpa [row,e] using hrefl b

end ImpDichotomy.CSP.Heterogeneous.ComponentCopy

namespace ImpDichotomy.CSP.Heterogeneous.ForkData

open Algebra Relations

variable {X : Type} {A : X → Type} {m n k : ℕ} [DecidableEq X] [∀ x,Nonempty (A x)]
  {P : System X A m} [∀ j,DecidableEq (P.constraint j).Index]
  {w : ∀ x,(Fin k → A x) → A x} (F : ForkData P w)
  (selected : Finset X)
  {Q : System (ComponentCopy.Variable selected) (fun y => A (ComponentCopy.parent selected y)) n}
  [∀ j,DecidableEq (Q.constraint j).Index]
  (G : ForkData Q (fun y => w (ComponentCopy.parent selected y)))

theorem exists_old_congruence_of_copied_original_weakening
    (x : selected) (u : OccurrenceAt Q (.inr x))
    (hinjP : ∀ j,Function.Injective (P.constraint j).scope)
    (hinjQ : Function.Injective (Q.constraint u.val.constraint).scope) (j : Fin m)
    (hweak : (Q.constraint u.val.constraint).WeakerOrEquivalent
      ((P.constraint j).renameVariables (ComponentCopy.parent selected) (ComponentCopy.copy selected)
        (ComponentCopy.parent_copy selected))) :
    ∃ p : OccurrenceAt P x.val,p.val.constraint=j ∧ F.congruenceAt p≤G.congruenceAt u := by
  obtain ⟨i,hi⟩ := hweak.1 (show Sum.inr x∈(Q.constraint u.val.constraint).scopeVariables from
    ⟨u.val.argument,u.property⟩)
  have hix : (P.constraint j).scope i=x.val := by
    have h := congrArg (ComponentCopy.parent selected) hi
    simpa only [Constraint.renameVariables,ComponentCopy.parent_copy] using h
  let p : OccurrenceAt P x.val := ⟨⟨j,i⟩,hix⟩
  refine ⟨p,rfl,?_⟩
  intro a b hab
  apply (G.congruenceAt_iff_semanticFork u hinjQ a b).mpr
  have hold := (F.congruenceAt_iff_semanticFork p (hinjP j) a b).mp hab
  have hsem := Constraint.semanticFork_mono hweak.2 (.inr x)
  rw [ComponentCopy.semanticFork_renamed_copy] at hsem
  exact hsem hold

theorem third_link_subset_congruence
    (x : selected) (u : OccurrenceAt Q (.inr x))
    (hinjQ : Function.Injective (Q.constraint u.val.constraint).scope)
    (R : Set (A x.val × A x.val)) (hrefl : ∀ a,(a,a)∈R)
    (hsymm : ∀ a b,(a,b)∈R → (b,a)∈R)
    (hweak : (Q.constraint u.val.constraint).WeakerOrEquivalent (ComponentCopy.linkConstraint selected ⟨x,R⟩)) :
    R⊆congruencePairs (G.congruenceAt u) := by
  rintro ⟨a,b⟩ hab
  apply (G.congruenceAt_iff_semanticFork u hinjQ a b).mpr
  exact Constraint.semanticFork_mono hweak.2 (.inr x)
    (ComponentCopy.linkConstraint_subset_semanticFork_copy selected x R hrefl hsymm hab)

end ImpDichotomy.CSP.Heterogeneous.ForkData
