import ImpDichotomy.Complexity.NonlinearDomainCatalogue

/-! # No proper nonempty catalogue choice in an empty or singleton domain -/

namespace ImpDichotomy.Complexity.NonlinearDomainCatalogue

variable {D : Type} [Fintype D] [DecidableEq D] {r : ℕ}

theorem choice_of_card_le_one (w : (Fin r→D)→D) (kind : Kind) (S : Finset D)
    (hsmall : S.card≤1) : choice w kind S=(false,∅) := by
  classical
  have hn : ¬∃B,Candidate w kind S B := by
    rintro ⟨B,hne,hproper,_⟩
    have hp := Finset.card_pos.mpr hne
    have hlt := Finset.card_lt_card hproper
    omega
  simp only [choice,dif_neg hn]

end ImpDichotomy.Complexity.NonlinearDomainCatalogue
