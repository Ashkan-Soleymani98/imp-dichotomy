import ImpDichotomy.Separation
import ImpDichotomy.Recovery

/-!
# Algebraic data for the pin-removal reduction

Combining rational separation, finite-monoid recovery, and variable renaming
gives the exact map and query needed in Proposition 5.6. The query remains of
degree at most `d`, and a nonzero query value forces pointwise recovery of the
selected image. The CSP gadget, hard source problem, and polynomial-time
reduction are separate obligations; no complexity claim is made here.
-/

namespace ImpDichotomy

theorem not_spanCondition_gives_pinRecovery_data
    {D : Type} [Fintype D] (Γ : Language D) (d : ℕ) (label : D → ℚ)
    (hspan : ¬ SpanCondition Γ d label) :
    ∃ (e : endomorphisms Γ) (G : MvPolynomial D ℚ),
      ¬ Covered Γ e ∧ G.totalDegree ≤ d ∧
      MvPolynomial.eval label G ≠ 0 ∧
      ∀ h : endomorphisms Γ,
        MvPolynomial.eval (label ∘ h.val) G ≠ 0 →
          ∃ k : endomorphisms Γ,
            ∀ b ∈ Set.range e.val, k.val (h.val b) = b := by
  classical
  obtain ⟨F, hdegree, hid, hcovered⟩ :=
    not_spanCondition_gives_separating_polynomial Γ d label hspan
  let values : endomorphisms Γ → ℚ :=
    fun u => MvPolynomial.eval (label ∘ u.val) F
  have hone : values 1 ≠ 0 := by
    change MvPolynomial.eval label F ≠ 0
    rw [hid]
    norm_num
  obtain ⟨e, he, hrecover⟩ :=
    exists_nonzero_recovering_element values ⟨1, hone⟩
  have hnotcovered : ¬ Covered Γ e := by
    intro hc
    exact he (hcovered ⟨e, hc⟩)
  refine ⟨e, pinRecoveryQuery e.val F, hnotcovered,
    pinRecoveryQuery_totalDegree_le_bound e.val F d hdegree, ?_, ?_⟩
  · rw [eval_pinRecoveryQuery]
    exact he
  · intro h hh
    have hvalue : values (h * e) ≠ 0 := by
      simpa only [values, pinRecoveryQuery, MvPolynomial.eval_rename,
        Function.comp_assoc] using hh
    obtain ⟨k, hk⟩ := hrecover h hvalue
    refine ⟨k, ?_⟩
    intro b hb
    obtain ⟨a, rfl⟩ := hb
    exact congrArg (fun u : endomorphisms Γ => u.val a) hk

end ImpDichotomy
