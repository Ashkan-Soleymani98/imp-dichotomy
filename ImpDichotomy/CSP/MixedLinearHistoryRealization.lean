import ImpDichotomy.CSP.StructuralHistoryBoundaryPropagation
import ImpDichotomy.CSP.LinearBoundaryCompletion

/-!
# The actual mixed-history propagation in source 9.9

At nonlinear stages 8.26 moves a boundary witness to the next restricted
body. At linear stages the literal internal-image formula keeps that same
row. Finite induction therefore realizes a boundary restriction in the
fully restricted current body, rather than merely in its initial image.
-/

namespace ImpDichotomy.CSP.AlgebraicReductions

open Algebra Relations ScopedInstance

variable {I : Type} [Fintype I] [DecidableEq I] {A : I → Type}
    [∀ i,Fintype (A i)] {r n : ℕ}

theorem structural_history_linear_boundary_realization
    (v : ∀ i,(Fin r → A i) → A i) (hv : ∀ i,IsSpecialWeakNearUnanimity (v i))
    (hr : 2 ≤ r) (S : StructuralDomainChain v n)
    {R : Set (∀ i,A i)} (hR : IsSubuniverse (productOperation v) R)
    (hne : ∀ j,∃ row∈R,∀ i,row i∈S.domains j i)
    (hsub : ∀ j i,∀ a∈S.domains j i,
      ∃ row∈R,(∀ q,row q∈S.domains j q) ∧ row i=a)
    (free : Finset I) (U : ∀ i,Set (A i))
    (hU : UniformStructuralFamily .linear
      (fun i => restrictedOperation (S.closed (Fin.last n) i))
      (fun i => {a : S.domains (Fin.last n) i | a.val∈U i}))
    (hUne : ∀ i,(U i).Nonempty) (hUsub : ∀ i,U i⊆S.domains (Fin.last n) i)
    (himages : ∀ k : Fin n,S.kinds k=.linear → ∀ i∉free,
      S.domains k.succ i=restrictedCoordinateImage R
        (fun q => if q∈free then S.domains k.succ q else S.domains k.castSucc q) i)
    (hprojection : ∃ row∈R,∀ i∈free,row i∈U i) :
    ∃ row∈R,(∀ i,row i∈S.domains (Fin.last n) i) ∧ ∀ i∈free,row i∈U i := by
  have allStages (j : Fin (n+1)) :
      ∃ row∈R,(∀ i,row i∈S.domains j i) ∧ ∀ i∈free,row i∈U i := by
    induction j using Fin.induction with
    | zero =>
      obtain ⟨row,hrow,hrowU⟩ := hprojection
      exact ⟨row,hrow,fun i => by rw [S.initial]; trivial,hrowU⟩
    | succ k ih =>
      by_cases hk : S.kinds k=.linear
      · obtain ⟨row,hrow,hrowS,hrowU⟩ := ih
        have hboundary (i : I) (hi : i∈free) : row i∈S.domains k.succ i :=
          S.domains_antitone k.succ (Fin.last n) (Fin.le_last _) i (hUsub i (hrowU i hi))
        refine ⟨row,hrow,?_,hrowU⟩
        intro i
        by_cases hi : i∈free
        · exact hboundary i hi
        · rw [himages k hk i hi]
          refine ⟨row,hrow,?_,rfl⟩
          intro q
          by_cases hq : q∈free
          · simpa only [if_pos hq] using hboundary q hq
          · simpa only [if_neg hq] using hrowS q
      · exact structural_history_boundary_step v hv hr S hR hne hsub free U hU hUne hUsub
          k (Or.inr hk) ih
  exact allStages (Fin.last n)

end ImpDichotomy.CSP.AlgebraicReductions
