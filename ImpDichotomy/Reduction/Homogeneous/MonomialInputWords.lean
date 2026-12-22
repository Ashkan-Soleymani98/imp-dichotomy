import ImpDichotomy.Reduction.Homogeneous.CircuitCoefficientVectors

/-!
# Literal factor words for the displayed monomial tables

Each positive table exponent contributes exactly that many repetitions
of its actual scope name. The word has length at most the fixed degree,
all natural names are in the declared variable range, and its exact
multiplicity vector is the bounded exponent used by coefficient vectors.
-/

namespace ImpDichotomy.Reduction.Homogeneous.MonomialInput

open Complexity Algorithm
open scoped BigOperators

variable {n d : ℕ}

def factorVariables (m : MonomialInput (Fin n) d) : List (Fin n) :=
  (List.finRange m.shape.arity).flatMap (fun i => List.replicate (m.shape.exponent i) (m.scope i))

def factorWord (m : MonomialInput (Fin n) d) : List ℕ :=
  (List.finRange m.shape.arity).flatMap (fun i => List.replicate (m.shape.exponent i) (m.scope i).val)

theorem factorVariables_map (m : MonomialInput (Fin n) d) :
    m.factorVariables.map Fin.val=m.factorWord := by
  simp only [factorVariables,factorWord,List.map_flatMap,List.map_replicate]

theorem factorVariables_length (m : MonomialInput (Fin n) d) :
    m.factorVariables.length=∑ i : Fin m.shape.arity,m.shape.exponent i := by
  simp only [factorVariables,List.length_flatMap,List.length_replicate]
  rw [←List.ofFn_eq_map,List.sum_ofFn]

theorem factorVariables_degree (m : MonomialInput (Fin n) d) : m.factorVariables.length≤d := by
  rw [m.factorVariables_length]
  exact m.shape.total_le

theorem factorWord_degree (m : MonomialInput (Fin n) d) : m.factorWord.length≤d := by
  rw [←m.factorVariables_map,List.length_map]
  exact m.factorVariables_degree

theorem factorWord_indices (m : MonomialInput (Fin n) d) (x : ℕ) (hx : x∈m.factorWord) : x<n := by
  rw [←m.factorVariables_map] at hx
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp hx
  exact i.isLt

theorem factorVariables_exponents (m : MonomialInput (Fin n) d) :
    (m.factorVariables : Multiset (Fin n)).toFinsupp=m.exponents := by
  ext x
  simp only [Multiset.toFinsupp_apply,Multiset.coe_count,factorVariables,List.count_flatMap,
    exponents,Finsupp.finset_sum_apply]
  rw [←List.ofFn_eq_map,List.sum_ofFn]
  apply Finset.sum_congr rfl
  intro i _
  by_cases h : m.scope i=x
  · simp [h]
  · simp [List.count_replicate,h,Ne.symm h]

theorem factorWord_count (m : MonomialInput (Fin n) d) (x : Fin n) :
    m.factorWord.count x.val=m.exponents x := by
  rw [←m.factorVariables_map,List.count_map_of_injective _ _ Fin.val_injective x]
  simpa only [Multiset.toFinsupp_apply,Multiset.coe_count] using
    congrArg (fun e : Fin n →₀ ℕ => e x) m.factorVariables_exponents

theorem factorWord_count_outside (m : MonomialInput (Fin n) d) (x : ℕ) (hx : n≤x) :
    m.factorWord.count x=0 := by
  apply List.count_eq_zero.mpr
  intro hmem
  have hlt := m.factorWord_indices x hmem
  omega

def factorTerm (m : MonomialInput (Fin n) d) : Term (Fin n) d where
  coefficient := RationalCoefficient.ofRat 1
  factors := m.factorVariables
  degree_le := m.factorVariables_degree

theorem factorTerm_word (m : MonomialInput (Fin n) d) : m.factorTerm.factors.map Fin.val=m.factorWord :=
  m.factorVariables_map

theorem factorTerm_exponents (m : MonomialInput (Fin n) d) :
    (m.factorTerm.factors : Multiset (Fin n)).toFinsupp=m.boundedExponent.val :=
  m.factorVariables_exponents

theorem factorTerm_polynomial (m : MonomialInput (Fin n) d) : m.factorTerm.toMvPolynomial=m.polynomial := by
  simp only [factorTerm,Term.toMvPolynomial,RationalCoefficient.value_ofRat,MvPolynomial.C_1,one_mul]
  rw [monomialPolynomial_eq_monomial,m.factorVariables_exponents,m.polynomial_eq_monomial]

end ImpDichotomy.Reduction.Homogeneous.MonomialInput
