import ImpDichotomy.Complexity.MachineGroebnerCoefficientGroups
import ImpDichotomy.Complexity.PolynomialMultiplesCorrectness
import ImpDichotomy.Algorithm.OrderedCoefficientQuery

/-! # Degree-safe multiplier grouping with exact polynomial meaning -/

namespace ImpDichotomy.Complexity.GroebnerCoefficientGroupMachine

open Algorithm LinearAlgebra MonomialMatrixMachine SparseCoefficientMachine

variable {n d M L : ℕ}

noncomputable def multiplier (e : Fin M ≃ BoundedMonomial (Fin n) d) (g : SparsePolynomial (Fin n) d) (c : Fin M → ℚ) :
    SparsePolynomial (Fin n) d := orderedCoefficientQuery e
      (fun j => if (e j).val.degree+g.toMvPolynomial.totalDegree≤d then c j else 0)

theorem productIndex_value (i : Fin L) (j : Fin M) : (finProdFinEquiv (i,j)).val=i.val*M+j.val := by
  change j.val+M*i.val=i.val*M+j.val
  ac_rfl

theorem one_canonical (e : Fin M ≃ BoundedMonomial (Fin n) d) (g : SparsePolynomial (Fin n) d)
    (hg : g.toMvPolynomial≠0) (c : Row (L*M)) (i : Fin L) :
    one d (g.terms.map IndexedPolynomialMachine.prepareTerm,(i.val,(catalogue e,RationalRowMachine.canonicalRow c)))=
      (multiplier e g (fun j => c (finProdFinEquiv (i,j)))).terms.map IndexedPolynomialMachine.prepareTerm := by
  rw [one,catalogue,RationalRowMachine.mapFrom_ofFn,multiplier,erase_orderedCoefficientQuery]
  apply congrArg List.ofFn
  funext j
  dsimp only
  simp only [List.length_ofFn]
  have hindex : i.val*M+j.val=(finProdFinEquiv (i,j)).val := (productIndex_value i j).symm
  change (if PolynomialMultiplesMachine.admissible d
      (g.terms.map IndexedPolynomialMachine.prepareTerm,(monomialData (e j),catalogue e)) then
        IndexedPolynomialMachine.lookupValue (i.val*M+(0+j.val),RationalRowMachine.canonicalRow c)
      else RationalCoefficient.rawZero,monomialData (e j)) = _
  rw [Nat.zero_add,hindex,RationalRowMachine.lookup_canonicalRow]
  have hguard := PolynomialMultiplesMachine.admissible_erased_degree e g hg (e j)
  by_cases hd:(e j).val.degree+g.toMvPolynomial.totalDegree≤d
  · rw [(hguard.mpr hd),if_pos hd]
    rfl
  · have hb : PolynomialMultiplesMachine.admissible d
        (g.terms.map IndexedPolynomialMachine.prepareTerm,(monomialData (e j),catalogue e))=false :=
      Bool.eq_false_iff.mpr (fun h => hd (hguard.mp h))
    rw [hb,if_neg hd]
    rfl

theorem group_canonical (e : Fin M ≃ BoundedMonomial (Fin n) d) (gs : Fin L → SparsePolynomial (Fin n) d)
    (hg : ∀ i,(gs i).toMvPolynomial≠0) (c : Row (L*M)) :
    group d (List.ofFn (fun i => (gs i).terms.map IndexedPolynomialMachine.prepareTerm),
      (catalogue e,RationalRowMachine.canonicalRow c))=
      List.ofFn (fun i => (multiplier e (gs i) (fun j => c (finProdFinEquiv (i,j)))).terms.map IndexedPolynomialMachine.prepareTerm) := by
  rw [group,RationalRowMachine.mapFrom_ofFn]
  apply congrArg List.ofFn
  funext i
  simpa only [Nat.zero_add] using one_canonical e (gs i) (hg i) c i

theorem orderedQuery_expansion (e : Fin M ≃ BoundedMonomial (Fin n) d) (r : Row M) :
    (orderedCoefficientQuery e r).toMvPolynomial=∑ j : Fin M,MvPolynomial.monomial (e j).val (r j) := by
  simp only [orderedCoefficientQuery,SparsePolynomial.toMvPolynomial,List.map_ofFn,List.sum_ofFn]
  apply Finset.sum_congr rfl
  intro j _
  change MvPolynomial.C (RationalCoefficient.ofRat (r j)).value *
    monomialPolynomial ((e j).val.toMultiset.sort (· ≤ ·)) = _
  rw [RationalCoefficient.value_ofRat,monomialPolynomial_eq_monomial,Multiset.sort_eq,
    Finsupp.toMultiset_toFinsupp,MvPolynomial.C_mul_monomial,mul_one]

theorem multiplier_product (e : Fin M ≃ BoundedMonomial (Fin n) d) (g : SparsePolynomial (Fin n) d)
    (hg : g.toMvPolynomial≠0) (c : Fin M → ℚ) :
    (multiplier e g c).toMvPolynomial*g.toMvPolynomial=
      ∑ j : Fin M,c j • (PolynomialMultiplesMachine.guarded e g (e j)).toMvPolynomial := by
  rw [multiplier,orderedQuery_expansion,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro j _
  rw [PolynomialMultiplesMachine.guarded_polynomial e g hg]
  by_cases h:(e j).val.degree+g.toMvPolynomial.totalDegree≤d
  · rw [if_pos h,if_pos h]
    rw [← smul_mul_assoc,MvPolynomial.smul_monomial,smul_eq_mul,mul_one]
  · simp only [if_neg h,MvPolynomial.monomial_zero,zero_mul,smul_zero]

theorem multiplier_product_degree (e : Fin M ≃ BoundedMonomial (Fin n) d) (g : SparsePolynomial (Fin n) d)
    (hg : g.toMvPolynomial≠0) (c : Fin M → ℚ) :
    ((multiplier e g c).toMvPolynomial*g.toMvPolynomial).totalDegree≤d := by
  have hterm (j : Fin M) : (PolynomialMultiplesMachine.guarded e g (e j)).toMvPolynomial.totalDegree≤d := by
    rw [PolynomialMultiplesMachine.guarded_polynomial e g hg]
    split_ifs with h
    · apply (MvPolynomial.totalDegree_mul _ _).trans
      rw [MvPolynomial.totalDegree_monomial _ one_ne_zero]
      exact h
    · simp
  have hm : (∑ j : Fin M,c j • (PolynomialMultiplesMachine.guarded e g (e j)).toMvPolynomial) ∈
      Groebner.truncatedIdealSpace (⊤ : Ideal (MvPolynomial (Fin n) ℚ)) d := by
    apply Submodule.sum_mem
    intro j _
    exact Submodule.smul_mem _ _ ⟨by trivial,hterm j⟩
  rw [← multiplier_product e g hg c] at hm
  exact hm.2

theorem grouped_identity (e : Fin M ≃ BoundedMonomial (Fin n) d) (gs : Fin L → SparsePolynomial (Fin n) d)
    (hg : ∀ i,(gs i).toMvPolynomial≠0) (c : Row (L*M)) (f : MvPolynomial (Fin n) ℚ)
    (hrep : f=∑ i : Fin L,∑ j : Fin M,c (finProdFinEquiv (i,j)) • (PolynomialMultiplesMachine.guarded e (gs i) (e j)).toMvPolynomial) :
    f=∑ i : Fin L,(multiplier e (gs i) (fun j => c (finProdFinEquiv (i,j)))).toMvPolynomial*(gs i).toMvPolynomial := by
  rw [hrep]
  apply Finset.sum_congr rfl
  intro i _
  exact (multiplier_product e (gs i) (hg i) _).symm

end ImpDichotomy.Complexity.GroebnerCoefficientGroupMachine
