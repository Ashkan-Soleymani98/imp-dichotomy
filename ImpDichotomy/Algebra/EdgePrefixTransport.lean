import ImpDichotomy.Algebra.EdgeIdentities
import ImpDichotomy.Algebra.MaltsevGeneration

/-! # Minority-fork transport for an edge algebra

This is Lemma 3.9 of Idziak et al.  It transports an actual witnessed
minority fork to any tuple with the same value at its fork coordinate.
-/

namespace ImpDichotomy.Algebra

open Reconstruction
open scoped Classical

variable {D : Type} {k n : ℕ}

theorem isSubuniverse_coordinatewise_term
    {t : (Fin k → D) → D} {C : Set (Fin n → D)}
    (hC : IsSubuniverse (coordinatewise t) C) {r : ℕ}
    (term : AlgebraTerm k (Fin r)) :
    IsSubuniverse (coordinatewise (term.operation t)) C := by
  intro a ha
  have h := hC.term_mem term a ha
  have heq : term.eval (coordinatewise t) a=coordinatewise (term.operation t) a := by
    funext x
    exact eval_powerOperation t term a x
  exact heq ▸ h

theorem edge_minority_fork_transport
    (d : (Fin 2 → D) → D) (p : (Fin 3 → D) → D) (s : (Fin k → D) → D)
    (haux : EdgeAuxiliaryIdentities d p s) (C : Set (Fin n → D))
    (hC : IsSubuniverse (coordinatewise p) C)
    (i : Fin n) (a b : D) (hminority : d ![a,b]=b)
    (hfork : PrefixFork C i a b) (f : Fin n → D) (hf : f∈C) (hfi : f i=a) :
    ∃ g∈C,(∀ j : Fin n,j.val < i.val → g j=f j) ∧ g i=b := by
  obtain ⟨u,hu,v,hv,hbefore,hui,hvi⟩ := hfork
  refine ⟨coordinatewise p ![f,u,v],hC _ (by
    intro j
    fin_cases j
    · exact hf
    · exact hu
    · exact hv),?_,?_⟩
  · intro j hj
    rw [coordinatewise_three_apply,hbefore j hj,haux.p_right]
  · rw [coordinatewise_three_apply,hfi,hui,hvi,haux.p_left,hminority]

end ImpDichotomy.Algebra
