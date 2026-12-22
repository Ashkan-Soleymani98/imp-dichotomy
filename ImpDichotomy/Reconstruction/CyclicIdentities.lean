import ImpDichotomy.Reconstruction.PrimeReconstruction

/-!
# The ordinary cyclic identity and translation-indexed operations

The paper uses positions `Fin p` and invariance under one cyclic rotation.
The arithmetic proof uses positions `ZMod p` and all translations. This file
proves the bridge, including preservation and idempotence under reindexing.
-/

namespace ImpDichotomy.Reconstruction

/-- Invariance under translation by one implies invariance under all
translations of a nonzero finite cyclic index set. -/
theorem isTranslationCyclic_of_shift_one {p : ℕ} [NeZero p] {A : Type}
    (t : (ZMod p → A) → A)
    (h1 : ∀ a : ZMod p → A, t (fun i => a (i + 1)) = t a) :
    IsTranslationCyclic t := by
  have hn : ∀ n : ℕ, ∀ a : ZMod p → A,
      t (fun i => a (i + (n : ZMod p))) = t a := by
    intro n
    induction n with
    | zero => intro a; simp
    | succ n ih =>
      intro a
      calc
        t (fun i => a (i + ((n + 1 : ℕ) : ZMod p))) =
            t (fun i => (fun j => a (j + (n : ZMod p))) (i + 1)) := by
          apply congrArg t
          funext i
          apply congrArg a
          push_cast
          ring
        _ = t (fun i => a (i + (n : ZMod p))) :=
          h1 (fun j => a (j + (n : ZMod p)))
        _ = t a := ih a
  intro s a
  simpa only [ZMod.natCast_zmod_val] using hn s.val a

/-- The usual cyclic identity on an ordered finite list of inputs. -/
def IsFinCyclic {p : ℕ} {A : Type} (t : (Fin p → A) → A) : Prop :=
  ∀ a : Fin p → A, t (fun i => a (finRotate p i)) = t a

theorem finRotate_eq_add_one {p : ℕ} [NeZero p] (i : Fin p) :
    finRotate p i = i + 1 := by
  cases p with
  | zero => exact Fin.elim0 i
  | succ n => exact finRotate_succ_apply i

/-- Reindex an ordinary finite-arity operation by the residue classes. -/
def zmodOperation {p : ℕ} [NeZero p] {A : Type}
    (t : (Fin p → A) → A) : (ZMod p → A) → A :=
  fun a => t (fun i => a (ZMod.finEquiv p i))

theorem zmodOperation_isTranslationCyclic {p : ℕ} [NeZero p] {A : Type}
    (t : (Fin p → A) → A) (hcyc : IsFinCyclic t) :
    IsTranslationCyclic (zmodOperation t) := by
  apply isTranslationCyclic_of_shift_one
  intro a
  change t (fun i => a (ZMod.finEquiv p i + 1)) =
    t (fun i => a (ZMod.finEquiv p i))
  simpa only [finRotate_eq_add_one, map_add, map_one] using
    hcyc (fun i => a (ZMod.finEquiv p i))

theorem zmodOperation_idempotent {p : ℕ} [NeZero p] {A : Type}
    (t : (Fin p → A) → A) (hidem : IsIdempotent t) :
    ∀ a : A, zmodOperation t (fun _ => a) = a := by
  intro a
  exact hidem a

theorem zmodOperation_preservesRelation {p : ℕ} [NeZero p] {X D : Type}
    (t : (Fin p → D) → D) (R : Set (X → D)) (hR : PreservesRelation t R) :
    PreservesRelation (zmodOperation t) R := by
  intro φ hφ
  exact hR (fun i => φ (ZMod.finEquiv p i)) (fun i => hφ (ZMod.finEquiv p i))

/-- A language polymorphism preserves the solutions of every instance,
including repeated variables, isolated variables, and nullary constraints. -/
theorem fin_polymorphism_preserves_solutions {p : ℕ} {X D : Type}
    (Γ : Language D) (t : (Fin p → D) → D) (ht : Preserves Γ t)
    (P : Instance Γ X) : PreservesRelation t P.Solutions := by
  intro φ hφ c hc
  exact ht c.symbol (fun i => φ i ∘ c.scope) (fun i => hφ i c hc)

section Reconstruction

variable {p : ℕ} [Fact p.Prime] {X D : Type} [Fintype X] [Fintype D]

/-- Local reconstruction with exactly the paper's ordinary finite cyclic
operation hypothesis, rather than an all-translations encoding assumption. -/
theorem fin_cyclic_mem_indicatorSpan_iff_pairs
    (d : ℕ) (t : (Fin p → D) → D) (hcyc : IsFinCyclic t)
    (hidem : IsIdempotent t) (R : Set (X → D)) (hR : PreservesRelation t R)
    (z : IndicatorSpace X D d) :
    z ∈ indicatorSpan d R ↔ ∀ S T, (z S, z T) ∈ pairSpace d R S T := by
  exact cyclic_mem_indicatorSpan_iff_pairs d (zmodOperation t)
    (zmodOperation_isTranslationCyclic t hcyc) (zmodOperation_idempotent t hidem)
    R (zmodOperation_preservesRelation t R hR) z

variable [DecidableEq X]

theorem fin_cyclic_indicatorSpan_eq_of_small_projections
    (d : ℕ) (t : (Fin p → D) → D) (hcyc : IsFinCyclic t)
    (hidem : IsIdempotent t) (R R' : Set (X → D))
    (hR : PreservesRelation t R) (hR' : PreservesRelation t R')
    (hp : ∀ U : Finset X, U.card ≤ 2 * d →
      relationProjection U R = relationProjection U R') :
    indicatorSpan d R = indicatorSpan d R' := by
  exact cyclic_indicatorSpan_eq_of_small_projections d (zmodOperation t)
    (zmodOperation_isTranslationCyclic t hcyc) (zmodOperation_idempotent t hidem)
    R R' (zmodOperation_preservesRelation t R hR)
    (zmodOperation_preservesRelation t R' hR') hp

end Reconstruction

end ImpDichotomy.Reconstruction
