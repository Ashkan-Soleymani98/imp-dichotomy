import ImpDichotomy.CSP.PairedGeneratedRelation
import ImpDichotomy.CSP.TernaryAntiswap
import ImpDichotomy.Algebra.TernaryChainSquare

/-! Complementary identifications in the actual paired-generated invariant. -/

namespace ImpDichotomy.CSP.AlgebraicReductions

open Algebra Algebra.OperationClone

variable {D : Type} [Fintype D] [Nontrivial D] {k : ℕ}

theorem pairedGenerated_pair23_forces01
    {w : (Fin k → D) → D} (hw : IsSpecialWeakNearUnanimity w) (hk : 2 ≤ k)
    (hsimple : IsSimple w) (hno : NoProperBinaryAbsorber w) (hnocenter : NoProperCenter w)
    {R : Set (Fin 3 → D)} (hR : (OperationClone.polynomial w).Invariant R)
    (hnot : ¬ ∃ e : ℕ, R.ncard = Fintype.card D ^ e)
    (hlarge01 : ∀ a : Fin 3 → D, a 0 = a 1 → a ∈ R)
    (hlarge02 : ∀ a : Fin 3 → D, a 0 = a 2 → a ∈ R)
    (hsmall12 : ∀ a ∈ R, a 1 = a 2 → ∀ p q : Fin 3, a p = a q)
    {a : Fin 4 → D} (ha : a ∈ pairedGenerated w) (h23 : a 2 = a 3) : a 0 = a 1 := by
  have hsubset : pairedGenerated w ⊆ ternaryChainSquare R :=
    invariantClosure_le hR.ternaryChainSquare (pairedTuples_subset_ternaryChainSquare hlarge01 hlarge02)
  exact ternaryChainSquare_pair23_forces01 hsmall12
    (fun a b c hab hba => ternary_first_pair_antiswap hw hk hsimple hno hnocenter hR hnot hlarge01 hsmall12 hab hba)
    (hsubset ha) h23

theorem pairedGenerated_pair01_forces23
    {w : (Fin k → D) → D} (hw : IsSpecialWeakNearUnanimity w) (hk : 2 ≤ k)
    (hsimple : IsSimple w) (hno : NoProperBinaryAbsorber w) (hnocenter : NoProperCenter w)
    {R : Set (Fin 3 → D)} (hR : (OperationClone.polynomial w).Invariant R)
    (hnot : ¬ ∃ e : ℕ, R.ncard = Fintype.card D ^ e)
    (hlarge01 : ∀ a : Fin 3 → D, a 0 = a 1 → a ∈ R)
    (hlarge02 : ∀ a : Fin 3 → D, a 0 = a 2 → a ∈ R)
    (hsmall12 : ∀ a ∈ R, a 1 = a 2 → ∀ p q : Fin 3, a p = a q)
    {a : Fin 4 → D} (ha : a ∈ pairedGenerated w) (h01 : a 0 = a 1) : a 2 = a 3 := by
  classical
  let e : Equiv.Perm (Fin 4) := (Equiv.swap 0 2).trans (Equiv.swap 1 3)
  have hmem := pairedGenerated_symmetric w a ha e
  have h23 : (fun i => a (e i)) 2 = (fun i => a (e i)) 3 := by
    simpa [e, Equiv.swap_apply_def] using h01
  have hout := pairedGenerated_pair23_forces01 hw hk hsimple hno hnocenter hR hnot
    hlarge01 hlarge02 hsmall12 hmem h23
  simpa [e, Equiv.swap_apply_def] using hout

end ImpDichotomy.CSP.AlgebraicReductions
