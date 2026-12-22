import ImpDichotomy.CSP.EndBlockEssentiality
import Mathlib.Data.Fintype.EquivFin

/-!
# Absorbing terms bound the arity of essential relations

This is the direction of Zhuk Lemma 7.4 needed by the center argument.
Choose one exceptional-coordinate witness for each input of the absorbing
term, at distinct actual coordinates. Applying that term gives a tuple in
the relation and in every absorbing coordinate, a contradiction.
-/

namespace ImpDichotomy.CSP.AlgebraicReductions

open Algebra

variable {D I K : Type} {r : ℕ}

structure RelativeEssential (B : Set D) (R : Set (I → D)) : Prop where
  no_full : ∀ a ∈ R, ¬ ∀ i, a i ∈ B
  witness : ∀ i, ∃ a ∈ R, ∀ j, j ≠ i → a j ∈ B

theorem RelativeEssential.false_of_absorbsWith [Nonempty K]
    {w : (Fin r → D) → D} {B : Set D} {R : Set (I → D)}
    (hE : RelativeEssential B R) (hR : IsSubuniverse (powerOperation w) R)
    (term : AlgebraTerm r K) (ht : AbsorbsWith w Set.univ B term) (e : K ↪ I) : False := by
  classical
  choose a ha haB using fun j : K => hE.witness (e j)
  let b : I → D := fun i => term.eval w (fun j => a j i)
  have hb : b ∈ R := by
    have h := hR.term_mem term a ha
    have heval := funext (eval_powerOperation w term a)
    change (fun i => term.eval w (fun j => a j i)) ∈ R
    exact heval ▸ h
  apply hE.no_full b hb
  intro i
  by_cases hex : ∃ j, e j = i
  · obtain ⟨j, hj⟩ := hex
    apply ht (fun l => a l i) (fun _ => Set.mem_univ _) j
    intro l hlj
    exact haB l i (fun hil => hlj (e.injective (hil.symm.trans hj.symm)))
  · let j : K := Classical.arbitrary K
    apply ht (fun l => a l i) (fun _ => Set.mem_univ _) j
    intro l _
    exact haB l i (fun hil => hex ⟨l, hil.symm⟩)

theorem RelativeEssential.arity_lt_absorbingTerm [Fintype I]
    {w : (Fin r → D) → D} {B : Set D} {R : Set (I → D)}
    (hE : RelativeEssential B R) (hR : IsSubuniverse (powerOperation w) R)
    {n : ℕ} (hn : 0 < n) (term : AlgebraTerm r (Fin n))
    (ht : AbsorbsWith w Set.univ B term) : Fintype.card I < n := by
  classical
  by_contra hlt
  have hle : Fintype.card (Fin n) ≤ Fintype.card I := by simpa using Nat.le_of_not_gt hlt
  letI : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  exact hE.false_of_absorbsWith hR term ht
    (Classical.choice (Function.Embedding.nonempty_of_card_le hle))

end ImpDichotomy.CSP.AlgebraicReductions
