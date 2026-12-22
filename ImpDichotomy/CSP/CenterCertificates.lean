import ImpDichotomy.CSP.CenterAbsorption
import ImpDichotomy.Algebra.MaximalClones

/-!
# Explicit center certificates for maximal-clone cases

These are the order, fixed-point-free permutation, and central-relation
branches of Zhuk Theorem 5.1. Each conclusion is proved from the concrete
preserved structure. The assertion that a proper maximal clone has one of
the listed structures is a separate unproved classification, and is not a
hypothesis hidden in these lemmas.
-/

namespace ImpDichotomy.CSP.AlgebraicReductions

open Algebra

variable {D : Type} {k n : ℕ}

theorem singleton_bot_isCenter [Fintype D] [PartialOrder D] [OrderBot D]
    {w : (Fin k → D) → D} (hw : IsSpecialWeakNearUnanimity w)
    (hmono : ∀ a b : Fin k → D, (∀ i, a i ≤ b i) → w a ≤ w b)
    (hno : NoProperBinaryAbsorber w) : IsCenter w ({⊥} : Set D) := by
  refine ⟨hw, ⟨{
    carrier := D
    finite := inferInstance
    operation := w
    special := hw
    relation := {p | p.1 ≤ p.2}
    compatible := hmono
    subdirect := ⟨fun a => ⟨a, le_rfl⟩, fun a => ⟨a, le_rfl⟩⟩
    no_binary_absorber := hno
    center_eq := ?_
  }⟩⟩
  ext a
  constructor
  · intro ha
    have haeq : a = ⊥ := Set.mem_singleton_iff.mp ha
    exact haeq.symm ▸ (fun b : D => (bot_le : ⊥ ≤ b))
  · intro ha
    exact Set.mem_singleton_iff.mpr (le_antisymm (ha ⊥) bot_le)

theorem exists_proper_center_of_monotone
    [Fintype D] [Nontrivial D] [PartialOrder D] [OrderBot D]
    {w : (Fin k → D) → D} (hw : IsSpecialWeakNearUnanimity w)
    (hmono : ∀ a b : Fin k → D, (∀ i, a i ≤ b i) → w a ≤ w b)
    (hno : NoProperBinaryAbsorber w) :
    ∃ C : Set D, C.Nonempty ∧ C ≠ Set.univ ∧ IsCenter w C := by
  refine ⟨{⊥}, ⟨⊥, Set.mem_singleton _⟩, ?_, singleton_bot_isCenter hw hmono hno⟩
  intro heq
  obtain ⟨a, ha⟩ := exists_ne (⊥ : D)
  have hamem : a ∈ ({⊥} : Set D) := heq.symm ▸ Set.mem_univ a
  exact ha (Set.mem_singleton_iff.mp hamem)

/-- A compatible central relation with nonempty full-row center supplies
the finite same-signature partner required in the definition of center. -/
theorem full_row_isCenter [Fintype D]
    {w : (Fin k → D) → D} (hw : IsSpecialWeakNearUnanimity w)
    (hno : NoProperBinaryAbsorber w) (R : Set (Fin (n + 1) → D))
    (hR : IsSubuniverse (powerOperation w) R)
    (hconstant : ∀ a : D, (fun _ : Fin (n + 1) => a) ∈ R)
    (hne : ({a : D | ∀ tail : Fin n → D, Fin.cons a tail ∈ R} : Set D).Nonempty) :
    IsCenter w {a | ∀ tail : Fin n → D, Fin.cons a tail ∈ R} := by
  obtain ⟨a₀, ha₀⟩ := hne
  refine ⟨hw, ⟨{
    carrier := Fin n → D
    finite := inferInstance
    operation := powerOperation w
    special := powerOperation_isSpecialWeakNearUnanimity hw
    relation := {p | Fin.cons p.1 p.2 ∈ R}
    compatible := ?_
    subdirect := ?_
    no_binary_absorber := hno.power hw.1.1
    center_eq := rfl
  }⟩⟩
  · intro a b hab
    have hmem := hR (fun i => Fin.cons (a i) (b i)) hab
    have heq : powerOperation w (fun i => Fin.cons (a i) (b i)) =
        Fin.cons (w a) (powerOperation w b) := by
      funext q
      refine Fin.cases ?_ (fun q => ?_) q <;> rfl
    change Fin.cons (w a) (powerOperation w b) ∈ R
    exact heq ▸ hmem
  · constructor
    · intro a
      refine ⟨fun _ => a, ?_⟩
      change Fin.cons a (fun _ : Fin n => a) ∈ R
      have heq : Fin.cons a (fun _ : Fin n => a) = fun _ : Fin (n + 1) => a := by
        funext q
        refine Fin.cases ?_ (fun q => ?_) q <;> rfl
      exact heq.symm ▸ hconstant a
    · intro b
      exact ⟨a₀, ha₀ b⟩

end ImpDichotomy.CSP.AlgebraicReductions

namespace ImpDichotomy.Algebra.OperationClone

variable {D : Type}

/-- Constants rule out the fixed-point-free graph case in Rosenberg's
classification, independently of any WNU identities. -/
theorem not_invariant_fixedPointFree_graph [Nonempty D]
    (C : OperationClone D) (hc : C.ContainsConstants) (e : D ≃ D)
    (hfree : ∀ d : D, e d ≠ d) :
    ¬ C.Invariant ({a : Fin 2 → D | a 1 = e (a 0)} : Set (Fin 2 → D)) := by
  intro hinv
  let d : D := Classical.arbitrary D
  have hconstant := hinv.constant_mem C hc d
  change d = e d at hconstant
  exact hfree d hconstant.symm

end ImpDichotomy.Algebra.OperationClone
