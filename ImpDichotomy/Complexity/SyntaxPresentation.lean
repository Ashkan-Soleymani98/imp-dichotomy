import ImpDichotomy.Complexity.SyntaxRenaming
import Mathlib.Data.Finsupp.Multiset

/-!
# Every bounded-degree polynomial has an exact sparse presentation

This existence construction uses the finite support and repeats variables
according to the actual exponent multiset. In the hardness reduction the
polynomial is a fixed parameter, so choosing its presentation is fixed
program preprocessing. No uniform conversion-time assertion is made here.
-/

namespace ImpDichotomy.Complexity

variable {X : Type} {d : ℕ}

noncomputable def exponentList (m : X →₀ ℕ) : List X := m.toMultiset.toList

theorem exponentList_length (m : X →₀ ℕ) :
    (exponentList m).length = m.sum (fun _ n => n) := by
  simp only [exponentList, Multiset.length_toList, Finsupp.card_toMultiset, id_eq]
  rfl

theorem monomialPolynomial_eq_list_prod (factors : List X) :
    monomialPolynomial factors = (factors.map (MvPolynomial.X : X → MvPolynomial X ℚ)).prod := by
  induction factors with
  | nil => rfl
  | cons x factors ih => simp only [monomialPolynomial, List.map_cons, List.prod_cons, ih]

theorem monomialPolynomial_exponentList (m : X →₀ ℕ) :
    monomialPolynomial (exponentList m) = MvPolynomial.monomial m (1 : ℚ) := by
  classical
  rw [monomialPolynomial_eq_list_prod]
  calc
    ((exponentList m).map (MvPolynomial.X : X → MvPolynomial X ℚ)).prod =
        (m.toMultiset.map (MvPolynomial.X : X → MvPolynomial X ℚ)).prod := by
      change ((m.toMultiset.toList : Multiset X).map MvPolynomial.X).prod = _
      rw [Multiset.coe_toList]
    _ = (Finsupp.mapDomain (MvPolynomial.X : X → MvPolynomial X ℚ) m).toMultiset.prod := by
      rw [Finsupp.toMultiset_map]
    _ = (Finsupp.mapDomain (MvPolynomial.X : X → MvPolynomial X ℚ) m).prod (fun p n => p ^ n) :=
      Finsupp.prod_toMultiset _
    _ = m.prod (fun x n => (MvPolynomial.X x : MvPolynomial X ℚ) ^ n) :=
      Finsupp.prod_mapDomain_index (fun p => pow_zero p) (fun p a b => pow_add p a b)
    _ = MvPolynomial.monomial m (1 : ℚ) := (MvPolynomial.monic_monomial_eq m).symm

noncomputable def supportTerm (f : MvPolynomial X ℚ) (hf : f.totalDegree ≤ d)
    (m : f.support) : Term X d where
  coefficient := RationalCoefficient.ofRat (f.coeff m.val)
  factors := exponentList m.val
  degree_le := (exponentList_length m.val).le.trans ((MvPolynomial.le_totalDegree m.property).trans hf)

theorem supportTerm_toMvPolynomial (f : MvPolynomial X ℚ) (hf : f.totalDegree ≤ d)
    (m : f.support) :
    (supportTerm f hf m).toMvPolynomial = MvPolynomial.monomial m.val (f.coeff m.val) := by
  simp only [Term.toMvPolynomial, supportTerm, RationalCoefficient.value_ofRat, monomialPolynomial_exponentList]
  simp [MvPolynomial.monomial_eq]

noncomputable def SparsePolynomial.ofMvPolynomial (f : MvPolynomial X ℚ) (hf : f.totalDegree ≤ d) :
    SparsePolynomial X d := ⟨f.support.attach.toList.map (supportTerm f hf)⟩

@[simp] theorem SparsePolynomial.ofMvPolynomial_toMvPolynomial (f : MvPolynomial X ℚ)
    (hf : f.totalDegree ≤ d) : (ofMvPolynomial f hf).toMvPolynomial = f := by
  classical
  simp only [ofMvPolynomial, SparsePolynomial.toMvPolynomial, List.map_map, Function.comp_def,
    supportTerm_toMvPolynomial, Finset.sum_map_toList]
  exact (Finset.sum_attach f.support (fun m => MvPolynomial.monomial m (f.coeff m))).trans
    (MvPolynomial.support_sum_monomial_coeff f)

theorem exists_sparse_presentation (f : MvPolynomial X ℚ) (hf : f.totalDegree ≤ d) :
    ∃ G : SparsePolynomial X d, G.toMvPolynomial = f :=
  ⟨SparsePolynomial.ofMvPolynomial f hf, SparsePolynomial.ofMvPolynomial_toMvPolynomial f hf⟩

end ImpDichotomy.Complexity
