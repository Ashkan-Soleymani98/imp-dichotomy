import ImpDichotomy.CSP.LinearMixingLinearHead

/-!
# Unconditional linear terminal mixing: Zhuk Lemma 8.27

Strong induction on the sum of the two chain parameters discharges both
actual smaller problems. A nonlinear first step uses the checked guard
intersection; two linear first steps use the checked pair-chart problem.
The symmetric nonlinear-first split is explicit before using the pointed
construction, so both first domains are genuinely linear in that branch.
All congruence images, relation projections, and joining carriers are the
actual constructions checked in the imported modules.
-/

namespace ImpDichotomy.CSP.AlgebraicReductions

open Algebra ScopedInstance

namespace LinearMixingProblem

private theorem positive_step {r s t N : ℕ}
    (ih : ∀ M < N, ∀ a b, a + b = M → ∀ Q : LinearMixingProblem r a b, Q.Concludes)
    (P : LinearMixingProblem r (s + 1) t) (hN : s + 1 + t = N) : P.Concludes := by
  by_cases hfirstA : P.leftChain.kinds 0 = .linear
  · by_cases hfirstB : P.rightChain.kinds 0 = .linear
    · obtain ⟨Q, hQ⟩ := P.exists_linear_head_problem hfirstA hfirstB
      have hQc := ih (s + t) (by omega) (s + t) 0 (by omega) Q
      obtain ⟨z, hz, hzA, hzB, hzAux⟩ := hQ hQc
      obtain ⟨T, hT⟩ := P.exists_tail_problem hz hzA hzB hzAux
      exact hT (ih (s + t) (by omega) s t rfl T)
    · cases t with
      | zero => exact (hfirstB P.rightLast).elim
      | succ t =>
          obtain ⟨z, hz, hzA, hzB, hzAux⟩ := P.flip.nonlinear_first_witness (by omega) hfirstB
          obtain ⟨Q, hQ⟩ := P.flip.exists_tail_problem hz hzA hzB hzAux
          have hQc := ih (t + (s + 1)) (by omega) t (s + 1) rfl Q
          exact P.concludes_flip.mp (hQ hQc)
  · obtain ⟨z, hz, hzA, hzB, hzAux⟩ := P.nonlinear_first_witness (by omega) hfirstA
    obtain ⟨Q, hQ⟩ := P.exists_tail_problem hz hzA hzB hzAux
    exact hQ (ih (s + t) (by omega) s t rfl Q)

theorem concludes {r s t : ℕ} (P : LinearMixingProblem r s t) : P.Concludes := by
  have haux : ∀ N a b, a + b = N → ∀ Q : LinearMixingProblem r a b, Q.Concludes := by
    intro N
    induction N using Nat.strong_induction_on with
    | h N ih =>
        intro a b hab Q
        cases a with
        | zero =>
            cases b with
            | zero => exact Q.base
            | succ b =>
                exact Q.concludes_flip.mp (positive_step ih Q.flip (by omega))
        | succ a => exact positive_step ih Q hab
  exact haux (s + t) s t rfl P

end LinearMixingProblem

theorem linear_terminal_three_corner_mixing
    {D E : Type} [Fintype D] [Fintype E] {r s t : ℕ}
    {w : (Fin r → D) → D} {u : (Fin r → E) → E}
    (hw : IsSpecialWeakNearUnanimity w) (hu : IsSpecialWeakNearUnanimity u) (hr : 2 ≤ r)
    {R : Set (D × E)} (hR : CompatibleRelation w u R) (hsub : IsSubdirect R)
    (A : StructuralChain w (s + 1)) (B : StructuralChain u (t + 1))
    (hA : A.kinds (Fin.last s) = .linear) (hB : B.kinds (Fin.last t) = .linear)
    (hcorner : ∃ a ∈ A.stages (Fin.last (s + 1)), ∃ b ∈ B.stages (Fin.last (t + 1)),
      ∃ a' b', (a, b') ∈ R ∧ (a', b) ∈ R ∧ (a', b') ∈ R)
    (hne : ∃ a ∈ A.stages (Fin.last s).castSucc,
      ∃ b ∈ B.stages (Fin.last t).castSucc, (a, b) ∈ R) :
    ∃ a ∈ A.stages (Fin.last (s + 1)), ∃ b ∈ B.stages (Fin.last (t + 1)), (a, b) ∈ R := by
  let P : LinearMixingProblem r s t := {
    leftCarrier := D
    rightCarrier := E
    leftFinite := inferInstance
    rightFinite := inferInstance
    leftOperation := w
    rightOperation := u
    leftSpecial := hw
    rightSpecial := hu
    arity := hr
    relation := R
    compatible := hR
    subdirect := hsub
    leftChain := A
    rightChain := B
    leftLast := hA
    rightLast := hB
    corner := hcorner
    prefixWitness := hne
  }
  exact P.concludes

end ImpDichotomy.CSP.AlgebraicReductions
