import ImpDichotomy.CSP.CrucialStableVariables

/-!
# The actual local branch choice of the source-9.6 construction

If two minimal occurring congruences are nonadjacent, their actual
occurrences are returned as the literal T2 inputs. Otherwise choose an
oldest nonstable variable and a minimal occurrence at that variable. Its
literal complete component is a genuine T3 candidate: it contains the
chosen variable in MinVar, and has an actual solution in the reduced
domains. If this component is linked and nonsubdirect, the concrete
terminal selection is returned instead. In every other case its ambient
solution set is subdirect, derived from the actual original
irreducibility in the nonlinked case.

This proves the branch selection, not the still separate assertion that
the constructed T3 remains unsatisfiable or has the source-9.14
characteristic comparisons.
-/

namespace ImpDichotomy.CSP.Heterogeneous.ForkData

open Algebra Relations

variable {X D : Type} [Fintype X] [DecidableEq X] [Fintype D] [DecidableEq D]
  {B : X → Finset D} {m r : ℕ} {P : System X (fun x => (B x : Set D)) m}
  [∀ j,DecidableEq (P.constraint j).Index]
  {w : ∀ x,(Fin r → (B x : Set D)) → (B x : Set D)} (F : ForkData P w)

theorem split_or_terminal_or_oldest_component
    (domains : ∀ x,Set (B x : Set D)) (hcr : P.IsCrucial w domains)
    (hirr : P.toScoped.IsIrreducible) (hnot : ¬F.IsConnected) (birth : X → ℕ) :
    (∃ x,∃ p q : OccurrenceAt P x,
      F.congruenceAt p∈F.firstCharacteristic x ∧ F.congruenceAt q∈F.firstCharacteristic x ∧
      ¬AreAdjacent (F.congruenceAt p) (F.congruenceAt q) ∧ F.congruenceAt p≠F.congruenceAt q) ∨
    Nonempty (NonSubdirectLinkedConnectedSelection P w) ∨
    (F.MinimalCongruencesAdjacent ∧ ∃ x,∃ p : OccurrenceAt P x,
      ¬F.IsStable x ∧ (∀ y,¬F.IsStable y → birth x≤birth y) ∧
      F.congruenceAt p∈F.firstCharacteristic x ∧ x∈F.componentMinVariables p.val.constraint ∧
      IsSubdirectRelation (F.componentSystem p.val.constraint).Solutions ∧
      ((F.componentSystem p.val.constraint).restrictedSolutions domains).Nonempty) := by
  classical
  by_cases hmin : F.MinimalCongruencesAdjacent
  · obtain ⟨x,hx,hocc,hbirth⟩ := F.exists_oldest_nonstable hcr hnot birth
    obtain ⟨u⟩ := hocc
    obtain ⟨c,hc,_⟩ := F.exists_firstCharacteristic_below u
    obtain ⟨p,hp⟩ := hc.1
    have hpmin : F.congruenceAt p∈F.firstCharacteristic x := hp.symm ▸ hc
    have hsat := F.component_restrictedSolutions_nonempty_of_crucial_not_connected hcr hnot p.val.constraint
    by_cases hlinked : (F.componentSystem p.val.constraint).IsLinked
    · by_cases hsub : IsSubdirectRelation (F.componentSystem p.val.constraint).Solutions
      · exact Or.inr (Or.inr ⟨hmin,x,p,hx,hbirth,hpmin,
          F.minimal_occurrence_component_contains_variable p hpmin,hsub,hsat⟩)
      · exact Or.inr (Or.inl ⟨F.component_nonsubdirect_linkedSelection p.val.constraint hlinked hsub⟩)
    · exact Or.inr (Or.inr ⟨hmin,x,p,hx,hbirth,hpmin,
        F.minimal_occurrence_component_contains_variable p hpmin,
        F.component_subdirect_of_irreducible_not_linked hirr p.val.constraint hlinked,hsat⟩)
  · exact Or.inl (F.exists_minimal_nonadjacent_of_not_minimalCongruencesAdjacent hmin)

end ImpDichotomy.CSP.Heterogeneous.ForkData
