import ImpDichotomy.Algebra.CyclicInduction
import ImpDichotomy.Reconstruction.CyclicIdentities

/-!
# Ordinary finite cyclic terms

The cyclic-term proof uses `ZMod p` positions and all translations. The
paper's ordinary `Fin p` cyclic polymorphism follows by the canonical
reindexing, preserving its syntactic term witness.
-/

namespace ImpDichotomy.Algebra

open CyclicCriterion Reconstruction

variable {D : Type} {k p : ℕ}

def finReindexedTerm [NeZero p] (term : AlgebraTerm k (ZMod p)) : AlgebraTerm k (Fin p) :=
  reindexTerm term (ZMod.finEquiv p).symm

theorem finReindexedTerm_isFinCyclic [NeZero p]
    (t : (Fin k → D) → D) (term : AlgebraTerm k (ZMod p))
    (hcyclic : ∀ (s : ZMod p) (a : ZMod p → D), term.eval t (rotate s a) = term.eval t a) :
    IsFinCyclic ((finReindexedTerm term).operation t) := by
  intro a
  change (reindexTerm term (ZMod.finEquiv p).symm).eval t (fun i => a (finRotate p i)) =
    (reindexTerm term (ZMod.finEquiv p).symm).eval t a
  rw [eval_reindexTerm, eval_reindexTerm]
  have hargs : (fun i : ZMod p => a (finRotate p ((ZMod.finEquiv p).symm i))) =
      rotate 1 (fun i => a ((ZMod.finEquiv p).symm i)) := by
    funext i
    change a (finRotate p ((ZMod.finEquiv p).symm i)) = a ((ZMod.finEquiv p).symm (i + 1))
    rw [finRotate_eq_add_one, map_add, map_one]
  rw [hargs]
  exact hcyclic 1 _

theorem exists_finCyclic_term_of_translation_cyclic_term [NeZero p]
    (t : (Fin k → D) → D) (term : AlgebraTerm k (ZMod p))
    (hcyclic : ∀ (s : ZMod p) (a : ZMod p → D), term.eval t (rotate s a) = term.eval t a) :
    ∃ s : (Fin p → D) → D, IsTermOperation t s ∧ IsFinCyclic s :=
  ⟨(finReindexedTerm term).operation t, ⟨finReindexedTerm term, rfl⟩,
    finReindexedTerm_isFinCyclic t term hcyclic⟩

theorem exists_cyclic_polymorphism_of_translation_cyclic_term [NeZero p]
    (Γ : Language D) (t : (Fin k → D) → D) (ht : Preserves Γ t) (hidem : IsIdempotent t)
    (term : AlgebraTerm k (ZMod p))
    (hcyclic : ∀ (s : ZMod p) (a : ZMod p → D), term.eval t (rotate s a) = term.eval t a) :
    ∃ s : (Fin p → D) → D, Preserves Γ s ∧ IsIdempotent s ∧ IsFinCyclic s :=
  ⟨(finReindexedTerm term).operation t,
    (finReindexedTerm term).operation_preserves ht,
    (finReindexedTerm term).operation_isIdempotent hidem,
    finReindexedTerm_isFinCyclic t term hcyclic⟩

end ImpDichotomy.Algebra
