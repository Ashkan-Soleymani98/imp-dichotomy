import ImpDichotomy.CSP.AlgebraicReductions
import ImpDichotomy.Algebra.LinearAlgebras

/-!
# Equal fiber cardinalities over an actual linear factor

The basic operation of a linear algebra is injective in each input.
Consequently every compatible binary relation has a fiber at its output
at least as large as each input fiber. The maximum fibers form a binary
absorber. Excluding proper absorbers makes every fiber attain the same
maximum, as in source 7.22.
-/

namespace ImpDichotomy.Algebra

open scoped BigOperators

variable {E : Type} {r : ℕ} {v : (Fin r → E) → E}

theorem LinearWitness.update_injective (h : LinearWitness v) (a : Fin r → E) (i : Fin r) :
    Function.Injective (fun x => v (Function.update a i x)) := by
  classical
  intro x y hxy
  apply h.equiv.injective
  funext j
  have hs := congrFun (congrArg h.equiv hxy) j
  rw [h.map_operation, h.map_operation] at hs
  have hargs (z : E) : (fun q => h.equiv (Function.update a i z q) j) =
      Function.update (fun q => h.equiv (a q) j) i (h.equiv z j) := by
    funext q
    by_cases hqi : q = i
    · subst q
      rw [Function.update_self, Function.update_self]
    · rw [Function.update_of_ne hqi, Function.update_of_ne hqi]
  change (∑ q, (fun q => h.equiv (Function.update a i x q) j) q) =
    ∑ q, (fun q => h.equiv (Function.update a i y q) j) q at hs
  rw [hargs x, hargs y, Finset.sum_update_of_mem (Finset.mem_univ i),
    Finset.sum_update_of_mem (Finset.mem_univ i)] at hs
  exact add_right_cancel hs

theorem IsLinear.update_injective (h : IsLinear v) (a : Fin r → E) (i : Fin r) :
    Function.Injective (fun x => v (Function.update a i x)) := by
  obtain ⟨_, ⟨witness⟩⟩ := h
  exact witness.update_injective a i

end ImpDichotomy.Algebra

namespace ImpDichotomy.CSP.AlgebraicReductions

open Algebra

variable {D E : Type} [Fintype D] [Fintype E] {r : ℕ}
    {w : (Fin r → D) → D} {v : (Fin r → E) → E}

noncomputable def binaryFiber (R : Set (D × E)) (a : D) : Finset E :=
  by classical exact Finset.univ.filter (fun b => (a,b) ∈ R)

omit [Fintype D] in
@[simp] theorem mem_binaryFiber (R : Set (D × E)) (a : D) (b : E) :
    b ∈ binaryFiber R a ↔ (a,b) ∈ R := by
  classical
  simp [binaryFiber]

omit [Fintype D] in
theorem binaryFiber_card_le_operation (hv : IsLinear v) {R : Set (D × E)}
    (hR : CompatibleRelation w v R) (hleft : ∀ a : D, ∃ b : E, (a,b) ∈ R)
    (a : Fin r → D) (i : Fin r) :
    (binaryFiber R (a i)).card ≤ (binaryFiber R (w a)).card := by
  classical
  choose b hb using (fun j => hleft (a j))
  let f : E → E := fun z => v (Function.update b i z)
  have hf : Function.Injective f := hv.update_injective b i
  have hmap : ∀ z ∈ binaryFiber R (a i), f z ∈ binaryFiber R (w a) := by
    intro z hz
    apply (mem_binaryFiber R _ _).mpr
    apply hR a (Function.update b i z)
    intro j
    by_cases hji : j = i
    · subst j
      simpa only [Function.update_self] using (mem_binaryFiber R _ _).mp hz
    · simpa only [Function.update_of_ne hji] using hb j
  exact Finset.card_le_card_of_injOn f hmap (fun _ _ _ _ h => hf h)

theorem binaryFiber_card_eq (hr : 2 ≤ r)
    (hv : IsLinear v) (hno : NoProperBinaryAbsorber w) {R : Set (D × E)}
    (hR : CompatibleRelation w v R) (hleft : ∀ a : D, ∃ b : E, (a,b) ∈ R)
    (a b : D) : (binaryFiber R a).card = (binaryFiber R b).card := by
  classical
  obtain ⟨c, _, hmax⟩ := Set.exists_max_image (Set.univ : Set D)
    (fun z => (binaryFiber R z).card) (Set.toFinite _) ⟨a, Set.mem_univ _⟩
  let C : Set D := {z | (binaryFiber R z).card = (binaryFiber R c).card}
  have hmax' (z : D) : (binaryFiber R z).card ≤ (binaryFiber R c).card := hmax z (Set.mem_univ _)
  have houtput (args : Fin r → D) (i : Fin r) (hi : args i ∈ C) : w args ∈ C := by
    apply Nat.le_antisymm (hmax' _)
    rw [← hi]
    exact binaryFiber_card_le_operation hv hR hleft args i
  let p : Fin r := ⟨0, by omega⟩
  let q : Fin r := ⟨1, by omega⟩
  have hqp : q ≠ p := by intro h; have := congrArg Fin.val h; simp only [q,p] at this; omega
  let term : AlgebraTerm r (Fin 2) := .node (fun j => .var (if j = p then 1 else 0))
  have heval (args : Fin 2 → D) : term.eval w args = pointed w p (args 0) (args 1) := by
    change w (fun j => args (if j = p then 1 else 0)) = w (oneException (args 0) (args 1) p)
    congr 1
    funext j
    by_cases hj : j = p <;> simp only [oneException,hj,if_true,if_false]
  have hC : BinaryAbsorbs w Set.univ C := by
    refine ⟨Set.subset_univ _, isSubuniverse_univ _, ?_, term, ?_⟩
    · intro args hargs
      exact houtput args p (hargs p)
    · intro args _ j hj
      rw [heval]
      fin_cases j
      · apply houtput _ p
        simpa only [oneException,if_pos rfl] using hj 1 (by decide)
      · apply houtput _ q
        simpa only [oneException,if_neg hqp] using hj 0 (by decide)
  have hfull := hno C ⟨c,rfl⟩ hC
  have ha : a ∈ C := hfull.symm ▸ Set.mem_univ a
  have hb : b ∈ C := hfull.symm ▸ Set.mem_univ b
  exact ha.trans hb.symm

end ImpDichotomy.CSP.AlgebraicReductions
