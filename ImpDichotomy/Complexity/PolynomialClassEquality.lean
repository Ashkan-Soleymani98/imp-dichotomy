import ImpDichotomy.Complexity.NPClosure

/-! # Literal equality of the checked deterministic and nondeterministic classes -/

namespace ImpDichotomy.Complexity

open Turing Computability MachineComposition

def PEqualsNP : Prop := {L : DecisionLanguage | InP L}={L : DecisionLanguage | InNP L}

theorem InP.inNP {L : DecisionLanguage} (hL : InP L) : InNP L := by
  obtain ⟨decider,⟨htime⟩,hcorrect⟩ := hL
  have hfirst := MachineComposition.comp VerifierInputsMachine.computableInPolyTime
    (productFirstTotalComputableInPolyTime bitsEncoding bitsEncoding)
  have hverify := MachineComposition.comp hfirst htime
  refine ⟨0,(fun pair : Bits × Bits => decider pair.1),⟨hverify⟩,?_⟩
  intro x
  constructor
  · intro hx
    exact ⟨[],by simp,(hcorrect x).mpr hx⟩
  · rintro ⟨_,_,h⟩
    exact (hcorrect x).mp h

theorem CoNPComplete.inP_implies_PEqualsNP {L : DecisionLanguage} (hcomplete : CoNPComplete L)
    (hL : InP L) : PEqualsNP := by
  apply Set.ext
  intro K
  change InP K ↔ InNP K
  constructor
  · exact InP.inNP
  · intro hK
    have hc : InCoNP Kᶜ := by simpa only [InCoNP,compl_compl] using hK
    obtain ⟨r⟩ := hcomplete.2 Kᶜ hc
    have hcomp := InP.of_manyOneReduction r hL
    simpa only [compl_compl] using hcomp.complement

end ImpDichotomy.Complexity
