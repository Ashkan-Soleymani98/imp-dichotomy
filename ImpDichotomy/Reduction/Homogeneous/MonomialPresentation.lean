import ImpDichotomy.Reduction.Homogeneous.CircuitPolynomials

/-!
# Every nonconstant bounded-degree monomial has a fixed-table presentation

Only its finitely many supported variables are listed, with positive
exponents. Thus the table name depends on the fixed degree bound, while
the variable names occur only in its injective scope. This finite choice
construction establishes semantic coverage; efficient numbering is a
separate part of the binary encoding algorithm.
-/

namespace ImpDichotomy.Reduction.Homogeneous

open scoped BigOperators
noncomputable section

theorem exists_monomialInput {X : Type} {d : ℕ} (s : X →₀ ℕ)
    (hne : s≠0) (hdegree : s.sum (fun _ n => n)≤d) :
    ∃ m : MonomialInput X d,m.polynomial=MvPolynomial.monomial s (1 : ℚ) := by
  classical
  let e := s.support.equivFin
  let scope : Fin s.support.card → X := fun i => (e.symm i).val
  have hscope (i : Fin s.support.card) : scope i∈s.support := (e.symm i).property
  have hpositive (i : Fin s.support.card) : 0<s (scope i) :=
    Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp (hscope i))
  have hsum : (∑ i : Fin s.support.card,s (scope i))=s.sum (fun _ n => n) := by
    calc
      (∑ i : Fin s.support.card,s (scope i)) = ∑ x : s.support,s x.val :=
        Equiv.sum_comp e.symm (fun x : s.support => s x.val)
      _ = s.sum (fun _ n => n) := Finset.sum_attach s.support (fun x => s x)
  have hcard : s.support.card≤d := by
    apply le_trans _ hdegree
    change s.support.card≤∑ x∈s.support,s x
    calc
      s.support.card = ∑ _x∈s.support,1 := by simp
      _ ≤ ∑ x∈s.support,s x := Finset.sum_le_sum (fun x hx =>
        Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp hx))
  have hcardpos : 0<s.support.card := by
    apply Finset.card_pos.mpr
    by_contra hs
    apply hne
    ext x
    by_contra hx
    exact hs ⟨x,Finsupp.mem_support_iff.mpr hx⟩
  let powers (i : Fin s.support.card) : Fin (d+1) :=
    ⟨s (scope i),Nat.lt_succ_of_le ((Finset.single_le_sum (fun _ _ => Nat.zero_le _)
      (hscope i)).trans hdegree)⟩
  let shape : MonomialShape d := ⟨⟨⟨s.support.card,Nat.lt_succ_of_le hcard⟩,powers⟩,
    hcardpos,hpositive,hsum.le.trans hdegree⟩
  let m : MonomialInput X d := ⟨shape,scope,fun a b h => e.symm.injective (Subtype.ext h)⟩
  refine ⟨m,?_⟩
  change (∏ i : Fin s.support.card,MvPolynomial.X (scope i)^s (scope i))=
    MvPolynomial.monomial s (1 : ℚ)
  calc
    (∏ i : Fin s.support.card,MvPolynomial.X (scope i)^s (scope i)) =
        ∏ x : s.support,MvPolynomial.X x.val^s x.val :=
      Equiv.prod_comp e.symm (fun x : s.support => (MvPolynomial.X x.val : MvPolynomial X ℚ)^s x.val)
    _ = ∏ x∈s.support,MvPolynomial.X x^s x :=
      Finset.prod_attach s.support (fun x => (MvPolynomial.X x : MvPolynomial X ℚ)^s x)
    _ = MvPolynomial.monomial s (1 : ℚ) := MvPolynomial.prod_X_pow_eq_monomial

end
end ImpDichotomy.Reduction.Homogeneous
