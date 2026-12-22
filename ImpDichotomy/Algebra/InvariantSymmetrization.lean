import ImpDichotomy.Algebra.MinimalNonpowerReflexive

/-!
# Symmetrizing the totally reflexive invariant

The actual invariant closure of the repeated-coordinate tuples is totally
reflexive and symmetric. In the least non-power arity at least four it is
proper. This implements Pinsker math/0211420, Theorem 2.1.12.
-/

namespace ImpDichotomy.Algebra.OperationClone

variable {D X Y : Type} {n : ℕ}

theorem Invariant.coordinate_preimage {C : OperationClone D} {R : Set (Y → D)}
    (hR : C.Invariant R) (e : Y → X) :
    C.Invariant {a : X → D | (fun y => a (e y)) ∈ R} := by
  intro m f hf a ha
  exact hR m f hf (fun r y => a r (e y)) ha

theorem invariantClosure_totallySymmetric (C : OperationClone D)
    {S : Set (Fin n → D)} (hS : TotallySymmetric S) :
    TotallySymmetric (C.invariantClosure S) := by
  intro a ha e R hR hSR
  exact ha {b : Fin n → D | (fun i => b (e i)) ∈ R}
    (hR.coordinate_preimage e) (fun b hb => hSR (hS b hb e))

def repeatedTuples (D : Type) (n : ℕ) : Set (Fin n → D) :=
  {a | ¬ Function.Injective a}

theorem repeatedTuples_totallySymmetric (D : Type) (n : ℕ) :
    TotallySymmetric (repeatedTuples D n) := by
  intro a ha e hinj
  exact ha (hinj.of_comp_right e.surjective)

theorem invariantClosure_repeatedTuples_reflexive (C : OperationClone D) (n : ℕ) :
    TotallyReflexive (C.invariantClosure (repeatedTuples D n)) :=
  fun _ ha => C.subset_invariantClosure _ ha

theorem exists_symmetric_reflexive_proper_of_nonpower [Fintype D] [Nontrivial D]
    (C : OperationClone D) (hc : C.ContainsConstants)
    {R : Set (Fin (n + 4) → D)} (hR : C.Invariant R)
    (hnot : ¬ ∃ e : ℕ, R.ncard = Fintype.card D ^ e)
    (hminimal : ∀ m < n + 4, ∀ S : Set (Fin m → D), C.Invariant S →
      ∃ e : ℕ, S.ncard = Fintype.card D ^ e) :
    ∃ S : Set (Fin (n + 4) → D), C.Invariant S ∧ TotallyReflexive S ∧
      TotallySymmetric S ∧ S ≠ Set.univ := by
  let S := C.invariantClosure (repeatedTuples D (n + 4))
  have hsubset : S ⊆ R := invariantClosure_le hR (nonpower_totallyReflexive C hc hR hnot hminimal)
  refine ⟨S, C.invariantClosure_invariant _, C.invariantClosure_repeatedTuples_reflexive _,
    C.invariantClosure_totallySymmetric (repeatedTuples_totallySymmetric D _), ?_⟩
  intro hfull
  have hRfull : R = Set.univ := Set.Subset.antisymm (Set.subset_univ _) (hfull ▸ hsubset)
  apply hnot
  refine ⟨n + 4, ?_⟩
  rw [hRfull, Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_fun, Fintype.card_fin]

end ImpDichotomy.Algebra.OperationClone
