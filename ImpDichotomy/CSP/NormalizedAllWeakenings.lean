import ImpDichotomy.CSP.FiniteAllWeakenings
import ImpDichotomy.CSP.SimultaneousCrucialCovers

/-! # Normalized finite systems for the literal all-weaker formula

Every compatible native finite system admits an equivalent normalized
expanded cover on exactly the same declared variables. Applying this to
the finite all-weaker conjunction yields a normalized cover with exactly
its assignment semantics. Unused names and nullary constraints remain
part of the actual finite system.
-/

namespace ImpDichotomy.CSP.Heterogeneous

open Algebra

variable {X : Type} [Fintype X] [DecidableEq X] {A : X → Type} {m r : ℕ}

theorem System.exists_equivalent_normalized_cover (P : System X A m)
    (w : ∀ x, (Fin r → A x) → A x) (hP : P.PreservedBy w) :
    ∃ Q : NormalizedSystem X A m, ExpandedCovering P id Q.system ∧
      Q.system.PreservedBy w ∧ Q.system.Solutions=P.Solutions := by
  classical
  choose scopes rows hclosed hnodummy hweak heq using
    (fun j => (P.constraint j).exists_normalized w (hP j))
  let Q : NormalizedSystem X A m := ⟨fun j => ⟨scopes j,rows j⟩⟩
  refine ⟨Q,?_,hclosed,?_⟩
  · constructor
    intro j
    exact Or.inl ⟨Subtype.val_injective,j,hweak j⟩
  · ext a
    constructor
    · intro ha j
      exact (Eq.to_iff (congrArg (fun T => a∈T) (heq j))).mp (ha j)
    · intro ha j
      exact (Eq.to_iff (congrArg (fun T => a∈T) (heq j))).mpr (ha j)

theorem System.exists_normalized_allWeaker_cover [∀ x, Finite (A x)]
    (P : System X A m) (w : ∀ x, (Fin r → A x) → A x) (hP : P.PreservedBy w)
    (hscope : ∀ j, Function.Injective (P.constraint j).scope) (selected : Fin m) :
    ∃ l : ℕ, ∃ Q : NormalizedSystem X A l, ExpandedCovering P id Q.system ∧
      Q.system.PreservedBy w ∧ Q.system.Solutions=P.solutionsAfterWeakening w selected := by
  obtain ⟨l,R,hRcover,hR,hRsem⟩ := P.exists_allWeaker_cover w hP hscope selected
  obtain ⟨Q,hQcover,hQ,hQsem⟩ := R.exists_equivalent_normalized_cover w hR
  exact ⟨l,Q,hRcover.trans hQcover,hQ,hQsem.trans hRsem⟩

theorem System.exists_normalized_allWeaker_expanded_cover [∀ x, Finite (A x)]
    (P : System X A m) (w : ∀ x, (Fin r → A x) → A x) (hP : P.PreservedBy w)
    (hscope : ∀ j, Function.Injective (P.constraint j).scope) (selected : Fin m) :
    ∃ C : NormalizedExpandedCover P w, Function.Surjective C.parent ∧
      ∀ E : ∀ x, Set (A x),
        (C.system.restrictedSolutions (fun y => E (C.parent y))).Nonempty ↔
          ∃ a∈P.solutionsAfterWeakening w selected, ∀ x, a x∈E x := by
  classical
  obtain ⟨l,Q,hcover,hQ,hsem⟩ := P.exists_normalized_allWeaker_cover w hP hscope selected
  let C : NormalizedExpandedCover P w := {
    Variables := X
    finite := inferInstance
    decidableEq := inferInstance
    parent := id
    count := l
    normalized := Q
    covering := hcover
    compatible := hQ
  }
  refine ⟨C,Function.surjective_id,?_⟩
  intro E
  change ({a | a∈Q.system.Solutions ∧ ∀ x, a x∈E x} : Set (∀ x, A x)).Nonempty ↔ _
  rw [hsem]
  rfl

end ImpDichotomy.CSP.Heterogeneous
