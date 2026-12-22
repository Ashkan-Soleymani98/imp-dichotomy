import ImpDichotomy.Complexity.MachineGeneralComposition
import ImpDichotomy.Complexity.MachineBasic

/-!
# Complexity closure from checked machine composition

These lemmas use the explicit finite TM2 construction, rather than the
unfinished composition declaration in Mathlib.
-/

namespace ImpDichotomy.Complexity

theorem PolynomialTime.comp {A B C : Type}
    {ea : Computability.FinEncoding A} {eb : Computability.FinEncoding B}
    {ec : Computability.FinEncoding C} {f : A → B} {g : B → C}
    (hf : PolynomialTime ea eb f) (hg : PolynomialTime eb ec g) :
    PolynomialTime ea ec (g ∘ f) := by
  obtain ⟨hf⟩ := hf
  obtain ⟨hg⟩ := hg
  exact ⟨MachineComposition.comp hf hg⟩

noncomputable def ManyOneReduction.trans {L K H : DecisionLanguage}
    (r : ManyOneReduction L K) (s : ManyOneReduction K H) : ManyOneReduction L H where
  map := s.map ∘ r.map
  time := r.time.comp s.time
  correct x := (r.correct x).trans (s.correct (r.map x))

theorem InP.of_manyOneReduction {L K : DecisionLanguage}
    (r : ManyOneReduction L K) (hK : InP K) : InP L := by
  obtain ⟨decide, htime, hcorrect⟩ := hK
  refine ⟨decide ∘ r.map, r.time.comp htime, ?_⟩
  intro x
  exact (hcorrect (r.map x)).trans (r.correct x).symm

theorem InP.complement {L : DecisionLanguage} (hL : InP L) : InP Lᶜ := by
  obtain ⟨decide, htime, hcorrect⟩ := hL
  refine ⟨Bool.not ∘ decide, htime.comp ⟨booleanNotComputableInPolyTime⟩, ?_⟩
  intro x
  change (!decide x) = true ↔ ¬ x ∈ L
  cases hd : decide x <;> simpa [hd] using not_congr (hcorrect x)

theorem inP_complement_iff (L : DecisionLanguage) : InP Lᶜ ↔ InP L := by
  constructor
  · intro h
    simpa only [compl_compl] using h.complement
  · exact InP.complement

end ImpDichotomy.Complexity
