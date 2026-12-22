import ImpDichotomy.CSP.LinearKernelRepair

/-!
# Guarded reduced repairs preserving a fixed old assignment

These repair the specified tuple, rather than inferring existence of an
unspecified open solution by contradiction. They retain the exact linear
quotient/nonlinear-domain and fork-below-linear-kernel guards. This makes
the actual after-cover assignment available to later path arguments.
-/

namespace ImpDichotomy.CSP.Relations

open Algebra AlgebraicReductions

variable {I : Type} {A : I → Type} [DecidableEq I] {k : ℕ}
  {w : ∀ i, (Fin k → A i) → A i} {R : Set (∀ i, A i)} {i : I}
  {c : OperationCongruence (w i)} [Finite (A i)]

omit [Finite (A i)] in
theorem coordinateFiber_isLinear_of_quotient (a : ∀ q, A q)
    (hrect : RectangularAt R i) (hfork : coordinateFork R i = congruencePairs c)
    (hw : IsIdempotent (w i)) (hlinear : IsLinear c.quotientOperation)
    {base : A i} (hbase : base ∈ coordinateFiber R a i) :
    IsLinearSubuniverse (w i) (coordinateFiber R a i) := by
  refine ⟨coordinateFiber_closed a i hrect hfork hw hbase, ?_⟩
  intro b hb b' hbb'
  rw [coordinateFiber_eq_class a i hrect hfork hbase] at hb ⊢
  exact c.setoid.trans hb (linearKernel_le c hlinear b b' hbb')

theorem fixed_reduced_repair_of_linear_quotient_nonlinear_domain
    (a : ∀ q, A q) (D : Set (A i)) (haD : a i ∈ D)
    (hrect : RectangularAt R i) (hfork : coordinateFork R i = congruencePairs c)
    (hw : IsSpecialWeakNearUnanimity (w i)) (hk : 2 ≤ k)
    (hc : IsIrreducibleCongruence c) (hlinear : IsLinear c.quotientOperation)
    (hD : BinaryAbsorbs (w i) Set.univ D ∨ IsCenter (w i) D ∨ IsPCSubuniverse (w i) D)
    (hcoord : a ∈ coordinateExtension R i (chosenStableCover hc)) :
    ∃ b ∈ D, b ∈ coordinateFiber R a i ∧ (a i,b) ∈ chosenStableCover hc := by
  obtain ⟨base,hbase,hpair⟩ := hcoord
  have hL := coordinateFiber_isLinear_of_quotient a hrect hfork hw.1.1 hlinear hbase
  have hne : ((coordinateFiber R a i) ∩ D).Nonempty := by
    rcases hD with hB | hC | hPC
    · exact hL.inter_binary_nonempty hk ⟨base,hbase⟩ hB ⟨a i,haD⟩
    · exact hL.inter_center_nonempty hk ⟨base,hbase⟩ hC ⟨a i,haD⟩
    · exact hL.inter_pc_nonempty hw hk ⟨base,hbase⟩ hPC ⟨a i,haD⟩
  obtain ⟨b,hb,hbD⟩ := hne
  refine ⟨b,hbD,hb,?_⟩
  apply coordinateFiber_cover_pair a i _ hbase hpair hb
  rw [hfork]
  exact chosenStableCover_stable hc

theorem fixed_reduced_repair_of_linear_domain_lt_kernel
    (a : ∀ q, A q) (D : Set (A i)) (haD : a i ∈ D)
    (hc : IsIrreducibleCongruence c) (hlt : c < linearKernel (w i))
    (hD : IsLinearSubuniverse (w i) D)
    (hcoord : a ∈ coordinateExtension R i (chosenStableCover hc)) :
    ∃ b ∈ D, b ∈ coordinateFiber R a i ∧ (a i,b) ∈ chosenStableCover hc := by
  obtain ⟨b,hb,hpair⟩ := hcoord
  exact ⟨b,hD.2 (a i) haD b (chosenStableCover_subset_congruence hc hlt hpair),hb,hpair⟩

end ImpDichotomy.CSP.Relations
