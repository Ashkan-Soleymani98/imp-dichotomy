import ImpDichotomy.CSP.CertifiedNonlinearOpenWitnesses

/-!
# Certified absorber/center open witnesses in every actual constraint arity

A proper subdirect selected table with a displayed coordinate has at
least two arguments. Two arguments use the checked one-consistency
repair. Three or more arguments use the original filled-block proof.
The selected after-cover assignment is retained in both branches.
-/

namespace ImpDichotomy.CSP.Heterogeneous.ForkData.DoubleCopy

open Algebra AlgebraicReductions Relations

variable {X : Type} {A : X → Type} {m k : ℕ} [Fintype X] [DecidableEq X]
  {P : System X A m} [∀ q,DecidableEq (P.constraint q).Index]
  {w : ∀ x,(Fin k → A x) → A x} (F : ForkData P w) [∀ x,Finite (A x)]

theorem exists_certified_open_of_absorber
    (root : Fin m) (hk : 3≤k) (hcycle : P.IsPathCycleConsistent)
    (r : Fin (F.componentList root).length)
    (i : (selectedConstraint F root (by omega) hcycle r).Index)
    (hinj : ∀ q,Function.Injective (P.constraint q).scope) (D : ∀ x,Set (A x))
    (hone : P.IsOneConsistentOn D) (hw : ∀ x,IsSpecialWeakNearUnanimity (w x))
    (hD : Absorbs (w (parent F root ((selectedConstraint F root (by omega) hcycle r).scope i)))
      Set.univ (D (parent F root ((selectedConstraint F root (by omega) hcycle r).scope i))))
    (hbefore : (prefixSystem F root (by omega) hcycle r.val).restrictedSolutions (fun y => D (parent F root y))=∅)
    (hafter : ((prefixSystem F root (by omega) hcycle (r.val+1)).restrictedSolutions
      (fun y => D (parent F root y))).Nonempty) :
    Nonempty (CertifiedOpenWitness F root (by omega) hcycle r i D) := by
  classical
  let C := selectedConstraint F root (by omega) hcycle r
  by_cases hthree : 3≤Fintype.card C.Index
  · exact exists_certified_open_of_absorber_arity_three_le F root hk hcycle r i hinj D
      hw hthree hD hbefore hafter
  · have htwo : 2≤Fintype.card C.Index := by
      by_contra hnot
      have hsmall : (Finset.univ : Finset C.Index).card≤1 := by simp only [Finset.card_univ]; omega
      have heq (q : C.Index) : q=i := (Finset.card_le_one.mp hsmall)
        q (Finset.mem_univ q) i (Finset.mem_univ i)
      have hfull : C.relation=Set.univ := by
        apply Set.eq_univ_of_forall
        intro a
        obtain ⟨row,hrow,hrowi⟩ := selectedConstraint_subdirect F root (by omega) hcycle r i (a i)
        have hroweq : row=a := by
          funext q
          rw [heq q]
          exact hrowi
        exact hroweq ▸ hrow
      exact (selectedConstraint_critical F root (by omega) hcycle r).meet_irreducible.proper hfull
    obtain ⟨j,_,hji⟩ := CoordinateBlocks.exists_mem_ne_of_two_le_card
      (Finset.univ : Finset C.Index) (by simpa only [Finset.card_univ] using htwo) i
    have hbinary : ∀ q : C.Index,q=i ∨ q=j := by
      intro q
      by_cases hqi : q=i
      · exact Or.inl hqi
      · by_cases hqj : q=j
        · exact Or.inr hqj
        · have hsub : ({i,j,q} : Finset C.Index)⊆Finset.univ := fun _ _ => Finset.mem_univ _
          have hcard := Finset.card_le_card hsub
          have htri : ({i,j,q} : Finset C.Index).card=3 := by
            simp [Ne.symm hji,Ne.symm hqi,Ne.symm hqj]
          rw [htri,Finset.card_univ] at hcard
          exact False.elim (hthree hcard)
    exact binary_nonempty_certifiedOpenWitness F root (by omega) hcycle r i j (Ne.symm hji)
      hbinary hinj D hone hafter

theorem exists_certified_open_of_binary_or_center
    (root : Fin m) (hk : 3≤k) (hcycle : P.IsPathCycleConsistent)
    (r : Fin (F.componentList root).length)
    (i : (selectedConstraint F root (by omega) hcycle r).Index)
    (hinj : ∀ q,Function.Injective (P.constraint q).scope) (D : ∀ x,Set (A x))
    (hone : P.IsOneConsistentOn D) (hw : ∀ x,IsSpecialWeakNearUnanimity (w x))
    (hD : BinaryAbsorbs (w (parent F root ((selectedConstraint F root (by omega) hcycle r).scope i)))
        Set.univ (D (parent F root ((selectedConstraint F root (by omega) hcycle r).scope i))) ∨
      IsCenter (w (parent F root ((selectedConstraint F root (by omega) hcycle r).scope i)))
        (D (parent F root ((selectedConstraint F root (by omega) hcycle r).scope i))))
    (hbefore : (prefixSystem F root (by omega) hcycle r.val).restrictedSolutions (fun y => D (parent F root y))=∅)
    (hafter : ((prefixSystem F root (by omega) hcycle (r.val+1)).restrictedSolutions
      (fun y => D (parent F root y))).Nonempty) :
    Nonempty (CertifiedOpenWitness F root (by omega) hcycle r i D) := by
  apply exists_certified_open_of_absorber F root hk hcycle r i hinj D hone hw _ hbefore hafter
  rcases hD with hD | hD
  · exact hD.toAbsorbs
  · exact hD.absorbs (by omega)

end ImpDichotomy.CSP.Heterogeneous.ForkData.DoubleCopy
