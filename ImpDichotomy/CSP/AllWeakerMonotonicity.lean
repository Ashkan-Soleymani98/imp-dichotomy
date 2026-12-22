import ImpDichotomy.CSP.AllWeakerSubdirectOccurrence

/-! # Simultaneous all-weaker subdirectness survives actual source weakenings -/

namespace ImpDichotomy.CSP.Heterogeneous

variable {X : Type} {A : X→Type} {m l r : ℕ}

theorem Constraint.WeakerThan.trans_weaker {c d e : Constraint X A}
    (hcd : c.WeakerThan d) (hde : d.WeakerOrEquivalent e) : c.WeakerThan e :=
  ⟨hcd.1.trans hde,fun hback => hcd.2 (hback.trans hde.2)⟩

theorem Constraint.allWeaker_mono_of_weaker {c d : Constraint X A}
    (h : c.WeakerOrEquivalent d) (w : ∀x,(Fin r→A x)→A x) :
    d.allWeaker w⊆c.allWeaker w := by
  intro a ha e he hweak
  exact ha e he (hweak.trans_weaker h)

theorem System.solutionsAfterAllWeakenings_mono_of_weaker
    {P : System X A m} {Q : System X A l}
    (h : ∀j,∃i,(Q.constraint j).WeakerOrEquivalent (P.constraint i))
    (w : ∀x,(Fin r→A x)→A x) :
    P.solutionsAfterAllWeakenings w⊆Q.solutionsAfterAllWeakenings w := by
  intro a ha j
  obtain ⟨i,hi⟩ := h j
  exact Constraint.allWeaker_mono_of_weaker hi w (ha i)

theorem System.allWeaker_subdirect_of_weaker [DecidableEq X]
    {P : System X A m} {Q : System X A l}
    (h : ∀j,∃i,(Q.constraint j).WeakerOrEquivalent (P.constraint i))
    (w : ∀x,(Fin r→A x)→A x)
    (hsub : Relations.IsSubdirectRelation (P.solutionsAfterAllWeakenings w)) :
    Relations.IsSubdirectRelation (Q.solutionsAfterAllWeakenings w) := by
  intro x v
  obtain ⟨a,ha,hx⟩ := hsub x v
  exact ⟨a,System.solutionsAfterAllWeakenings_mono_of_weaker h w ha,hx⟩

end ImpDichotomy.CSP.Heterogeneous
