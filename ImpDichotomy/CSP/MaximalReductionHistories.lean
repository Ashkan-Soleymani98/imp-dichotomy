import ImpDichotomy.CSP.ReductionStrategyBounds

/-! # Finite maximality for certified histories on one fixed variable set

The existing literal mass decrease bounds every strategy length. Thus any
nonempty class of certified histories has a longest member. An actual
extension construction can be consumed to obtain a terminal member.
-/

namespace ImpDichotomy.CSP.ScopedInstance.ReductionStrategy

variable {X D : Type} {r : ℕ} {w : (Fin r → D) → D} {P : ScopedInstance X D}

theorem exists_maximal_history (valid : ReductionStrategy P w → Prop)
    (hne : ∃ S,valid S) :
    ∃ S,valid S ∧ ∀ T,valid T → T.length≤S.length := by
  classical
  let lengths : Set ℕ := {L | ∃ S : ReductionStrategy P w,valid S ∧ S.length=L}
  have hlengths : lengths.Nonempty := by
    obtain ⟨S,hS⟩ := hne
    exact ⟨S.length,S,hS,rfl⟩
  have hfinite : lengths.Finite := by
    apply (Set.finite_Iic (∑ x∈P.vars,(P.domains x).card)).subset
    rintro L ⟨S,_,rfl⟩
    exact S.length_le_initial_mass
  obtain ⟨L,⟨S,hS,rfl⟩,hmax⟩ := Set.exists_max_image lengths id hfinite hlengths
  exact ⟨S,hS,fun T hT => hmax T.length ⟨T,hT,rfl⟩⟩

theorem exists_terminal_history (valid terminal : ReductionStrategy P w → Prop)
    (hne : ∃ S,valid S)
    (extend : ∀ S,valid S → ¬terminal S → ∃ T,valid T ∧ S.length<T.length) :
    ∃ S,valid S ∧ terminal S := by
  obtain ⟨S,hS,hmax⟩ := exists_maximal_history valid hne
  refine ⟨S,hS,?_⟩
  by_contra hbad
  obtain ⟨T,hT,hlt⟩ := extend S hS hbad
  exact Nat.not_lt_of_ge (hmax T hT) hlt

end ImpDichotomy.CSP.ScopedInstance.ReductionStrategy
