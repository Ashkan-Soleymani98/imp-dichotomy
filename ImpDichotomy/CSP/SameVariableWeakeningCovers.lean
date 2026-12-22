import ImpDichotomy.CSP.AllWeakerMonotonicity
import ImpDichotomy.CSP.ExpandedDomainConsistency

/-! # Actual cycle and all-weaker guards for literal same-variable weakenings -/

namespace ImpDichotomy.CSP.Heterogeneous

variable {X : Type} {A : X→Type} {m l r : ℕ} {P : System X A m} {Q : System X A l}

theorem System.expandedCovering_id_of_weaker
    (hinj : ∀j,Function.Injective (Q.constraint j).scope)
    (hweak : ∀j,∃i,(Q.constraint j).WeakerOrEquivalent (P.constraint i)) :
    ExpandedCovering P id Q := by
  constructor
  intro j
  obtain ⟨i,hi⟩ := hweak j
  exact Or.inl ⟨hinj j,i,hi⟩

theorem System.solutions_subset_of_weaker
    (hweak : ∀j,∃i,(Q.constraint j).WeakerOrEquivalent (P.constraint i)) :
    P.Solutions⊆Q.Solutions := by
  intro a ha j
  obtain ⟨i,hi⟩ := hweak j
  exact hi.2 (ha i)

theorem System.pathCycleConsistent_of_weaker [∀x,Nonempty (A x)]
    (hinjP : ∀j,Function.Injective (P.constraint j).scope)
    (hinjQ : ∀j,Function.Injective (Q.constraint j).scope)
    (hweak : ∀j,∃i,(Q.constraint j).WeakerOrEquivalent (P.constraint i))
    (hcycle : P.IsPathCycleConsistent) : Q.IsPathCycleConsistent :=
  (System.expandedCovering_id_of_weaker hinjQ hweak).path_cycle hinjP hcycle

theorem System.oneConsistentOn_of_weaker
    (hinjP : ∀j,Function.Injective (P.constraint j).scope)
    (hinjQ : ∀j,Function.Injective (Q.constraint j).scope)
    (hweak : ∀j,∃i,(Q.constraint j).WeakerOrEquivalent (P.constraint i))
    (D : ∀x,Set (A x)) (hD : ∀x,(D x).Nonempty) (hP : P.IsOneConsistentOn D) :
    Q.IsOneConsistentOn D :=
  (System.expandedCovering_id_of_weaker hinjQ hweak).oneConsistentOn hinjP D hD hP

end ImpDichotomy.CSP.Heterogeneous
