import ImpDichotomy.CSP.LinearIrreducibleFibers
import ImpDichotomy.CSP.CoordinateForkQuotients
import ImpDichotomy.CSP.LinearClassPresentation
import ImpDichotomy.CSP.CoordinateFibers

/-!
# A failing minimal-linear tuple has a nonlinear fork quotient

If every actual coordinate-fork quotient were linear, each actual
minimal linear domain would lie in a single fork class. Any existing
reduced row would then make every reduced tuple a row by rectangular
saturation. Consequently an actual failing reduced tuple selects a
coordinate whose fork quotient is nonlinear. This selects a repair
coordinate rather than asserting a false repair at every coordinate.
-/

namespace ImpDichotomy.CSP.Relations

open Algebra AlgebraicReductions

theorem exists_nonlinear_fork_quotient_of_reduced_failure
    {I : Type} [Fintype I] [DecidableEq I] {A : I → Type} [∀ i,Finite (A i)]
    {k : ℕ} (w : ∀ i,(Fin k → A i) → A i) (hw : ∀ i,IsIdempotent (w i))
    (hk : 2 ≤ k) {R : Set (∀ i,A i)} (hR : IsSubuniverse (productOperation w) R)
    (hsub : IsSubdirectRelation R) (hrect : IsRectangular R)
    (D : ∀ i,Set (A i))
    (hD : ∀ i,IsMinimalNonemptySubuniverseOf (IsLinearSubuniverse (w i)) (D i))
    {row a : ∀ i,A i} (hrow : row∈R) (hrowD : ∀ i,row i∈D i)
    (haD : ∀ i,a i∈D i) (ha : a∉R) :
    ∃ i,¬IsLinear (coordinateCongruence w hR hsub i (hrect i)).quotientOperation := by
  classical
  by_contra hnone
  push_neg at hnone
  have hforks : ∀ i,(row i,a i)∈coordinateFork R i := by
    intro i
    obtain ⟨b,_,heq⟩ := minimal_nonempty_linear_is_kernel_class (hw i) hk (hD i)
    have hbr' : row i∈{d | (linearKernel (w i)).setoid.r b d} := heq ▸ hrowD i
    have hba' : a i∈{d | (linearKernel (w i)).setoid.r b d} := heq ▸ haD i
    have hbr : (linearKernel (w i)).setoid.r b (row i) := hbr'
    have hba : (linearKernel (w i)).setoid.r b (a i) := hba'
    exact linearKernel_le (coordinateCongruence w hR hsub i (hrect i)) (hnone i)
      (row i) (a i) ((linearKernel (w i)).setoid.trans
        ((linearKernel (w i)).setoid.symm hbr) hba)
  exact ha ((CoordinateForkQuotients.saturated hrect hforks).mp hrow)

theorem fixed_reduced_repair_of_nonlinear_quotient_linear_domain
    {I : Type} {A : I → Type} [DecidableEq I] {k : ℕ}
    {w : ∀ i,(Fin k → A i) → A i} {R : Set (∀ i,A i)} {i : I}
    [Finite (A i)] {c : OperationCongruence (w i)}
    (a : ∀ q,A q) (D : Set (A i)) (haD : a i∈D)
    (hk : 2 ≤ k) (hno : NoProperBinaryAbsorber (w i))
    (hrect : RectangularAt R i) (hfork : coordinateFork R i=congruencePairs c)
    (hc : IsIrreducibleCongruence c) (hnotlinear : ¬IsLinear c.quotientOperation)
    (hD : IsLinearSubuniverse (w i) D)
    (hcoord : a∈coordinateExtension R i (chosenStableCover hc)) :
    ∃ b∈D,b∈coordinateFiber R a i ∧ (a i,b)∈chosenStableCover hc := by
  obtain ⟨base,hbase,hpair⟩ := hcoord
  obtain ⟨b,hb,hclass⟩ := chosenStableCover_fiber_meets_linear_of_nonlinear_quotient
    hk hno c hc hnotlinear hD (a i) base haD hpair
  have hrow := hrect (Function.update a i base) hbase b (by
    rw [Function.update_self,hfork]
    exact hclass)
  have hrepair : b∈coordinateFiber R a i := by
    simpa only [coordinateFiber,Function.update_idem] using hrow
  have hstable : StableBinary (coordinateFork R i) (chosenStableCover hc) := by
    rw [hfork]
    exact chosenStableCover_stable hc
  exact ⟨b,hb,hrepair,coordinateFiber_cover_pair a i hstable hbase hpair hrepair⟩

end ImpDichotomy.CSP.Relations
