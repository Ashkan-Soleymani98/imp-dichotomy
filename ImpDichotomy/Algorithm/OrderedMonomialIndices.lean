import ImpDichotomy.Algorithm.OrderedPolynomialCoordinates

/-! # Explicit decreasing monomial-order coordinates

Sort the already complete, duplicate-free bounded-monomial list. The exact
coordinate equivalence is strictly decreasing in the chosen monomial order.
This module proves the algebraic order contract; a binary sorting-machine
certificate is a separate runtime stage.
-/

namespace ImpDichotomy.Algorithm

open scoped MonomialOrder

variable {n d : ℕ}

def monomialDescending (m : MonomialOrder (Fin n))
    (α β : BoundedMonomial (Fin n) d) : Prop := m.toSyn β.val ≤ m.toSyn α.val

instance monomialDescending_decidable (m : MonomialOrder (Fin n)) :
    DecidableRel (monomialDescending (d := d) m) := by
  intro a b
  unfold monomialDescending
  infer_instance

instance monomialDescending_total (m : MonomialOrder (Fin n)) :
    IsTotal (BoundedMonomial (Fin n) d) (monomialDescending m) where
  total _ _ := le_total _ _

instance monomialDescending_trans (m : MonomialOrder (Fin n)) :
    IsTrans (BoundedMonomial (Fin n) d) (monomialDescending m) where
  trans _ _ _ hab hbc := le_trans hbc hab

noncomputable def orderedMonomials (m : MonomialOrder (Fin n)) (d : ℕ) : List (BoundedMonomial (Fin n) d) :=
  (finiteMonomials n d).insertionSort (monomialDescending m)

theorem orderedMonomials_complete (m : MonomialOrder (Fin n)) (d : ℕ) (α : BoundedMonomial (Fin n) d) :
    α ∈ orderedMonomials m d := (List.mem_insertionSort (monomialDescending m)).mpr (finiteMonomials_complete n d α)

theorem orderedMonomials_nodup (m : MonomialOrder (Fin n)) (d : ℕ) :
    (orderedMonomials m d).Nodup := (List.perm_insertionSort _ _).nodup_iff.mpr (finiteMonomials_nodup n d)

theorem orderedMonomials_sorted (m : MonomialOrder (Fin n)) (d : ℕ) :
    (orderedMonomials m d).Sorted (monomialDescending m) := List.sorted_insertionSort _ _

noncomputable def orderedMonomialEquiv (m : MonomialOrder (Fin n)) (d : ℕ) :
    Fin (orderedMonomials m d).length ≃ BoundedMonomial (Fin n) d :=
  List.Nodup.getEquivOfForallMemList _ (orderedMonomials_nodup m d) (orderedMonomials_complete m d)

theorem orderedMonomialEquiv_strictAnti (m : MonomialOrder (Fin n)) (d : ℕ) :
    StrictAnti (fun i : Fin (orderedMonomials m d).length => m.toSyn (orderedMonomialEquiv m d i).val) := by
  intro i j hij
  have hle := (orderedMonomials_sorted m d).rel_get_of_lt hij
  change m.toSyn (orderedMonomialEquiv m d j).val ≤ m.toSyn (orderedMonomialEquiv m d i).val at hle
  apply lt_of_le_of_ne hle
  intro heq
  have hmono : orderedMonomialEquiv m d j = orderedMonomialEquiv m d i := Subtype.ext (m.toSyn.injective heq)
  exact (ne_of_gt hij) ((orderedMonomialEquiv m d).injective hmono)

theorem orderedMonomials_length (m : MonomialOrder (Fin n)) (d : ℕ) :
    (orderedMonomials m d).length = (n+d).choose d := by
  rw [orderedMonomials, (List.perm_insertionSort _ _).length_eq, finiteMonomials_length]

theorem grlex_pivot_degree (b : LinearAlgebra.PivotRow
    (orderedMonomials (MonomialOrder.degLex (σ := Fin n)) d).length) :
    MonomialOrder.degLex.degree (OrderedPolynomialCoordinates.polynomialMap
      (orderedMonomialEquiv (MonomialOrder.degLex (σ := Fin n)) d) b.row) =
        (orderedMonomialEquiv (MonomialOrder.degLex (σ := Fin n)) d b.pivot).val :=
  OrderedPolynomialCoordinates.leading_degree_pivot _ _ (orderedMonomialEquiv_strictAnti _ _) b

end ImpDichotomy.Algorithm
