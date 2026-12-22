import ImpDichotomy.Reduction.Homogeneous.MonomialPresentation
import ImpDichotomy.Reduction.Homogeneous.LinearCombinationCircuits
import ImpDichotomy.Reduction.Homogeneous.RestrictedEncodingSemantics

/-!
# Bounded-degree input polynomials have restricted homogeneous encodings

The actual finite-support expansion supplies one monomial-table output
for each nonconstant supported monomial. The constant term uses the
existing scale input. An explicit linear-combination circuit then
decodes to the original polynomial, with two gates per supported term
and one initial zero gate. The numbering choices in this semantic
construction do not yet carry a binary-time certificate.
-/

namespace ImpDichotomy.Reduction.Homogeneous

noncomputable section

def linearCombinationQuery {X : Type} {d m : ℕ}
    (monomials : Fin m → MonomialInput X d) (terms : List (ℚ × (Unit ⊕ Fin m))) :
    CircuitQuery X d where
  monomialCount := m
  monomials := monomials
  gateCount := (CircuitProgram.linearCombination (.inl ()) terms).gateCount
  circuit := (CircuitProgram.linearCombination (.inl ()) terms).circuit
  outputRef := (CircuitProgram.linearCombination (.inl ()) terms).outputRef

theorem linearCombinationQuery_polynomial {X : Type} {d m : ℕ}
    (monomials : Fin m → MonomialInput X d) (terms : List (ℚ × (Unit ⊕ Fin m))) :
    (linearCombinationQuery monomials terms).polynomial=
      (terms.map (fun t => t.1 • Sum.elim (fun _ => (1 : MvPolynomial X ℚ))
        (fun i => (monomials i).polynomial) t.2)).sum :=
  CircuitProgram.linearCombination_output _ _ _

theorem exists_polynomialCircuitQuery {X : Type} {d : ℕ} (f : MvPolynomial X ℚ)
    (hdegree : f.totalDegree≤d) :
    ∃ Q : CircuitQuery X d,Q.polynomial=f ∧ Q.monomialCount≤f.support.card ∧
      Q.gateCount=2*f.support.card+1 := by
  classical
  let N := f.support.erase 0
  let e := N.equivFin
  have hm : ∀ s : N,∃ m : MonomialInput X d,m.polynomial=MvPolynomial.monomial s.val (1 : ℚ) := by
    intro s
    have hs := Finset.mem_erase.mp s.property
    exact exists_monomialInput s.val hs.1 ((MvPolynomial.le_totalDegree hs.2).trans hdegree)
  choose mon hmon using hm
  let monomials : Fin N.card → MonomialInput X d := fun i => mon (e.symm i)
  let ref (s : f.support) : Unit ⊕ Fin N.card :=
    if h : s.val=0 then .inl () else .inr (e ⟨s.val,Finset.mem_erase.mpr ⟨h,s.property⟩⟩)
  let terms : List (ℚ × (Unit ⊕ Fin N.card)) :=
    f.support.attach.toList.map (fun s => (f.coeff s.val,ref s))
  let Q := linearCombinationQuery monomials terms
  have href (s : f.support) : Sum.elim (fun _ => (1 : MvPolynomial X ℚ))
      (fun i => (monomials i).polynomial) (ref s)=MvPolynomial.monomial s.val (1 : ℚ) := by
    dsimp only [ref]
    split_ifs with hs
    · simp [hs]
    · dsimp only [Sum.elim_inr,monomials]
      rw [e.symm_apply_apply]
      exact hmon _
  have hterms : (terms.map (fun t => t.1 • Sum.elim (fun _ => (1 : MvPolynomial X ℚ))
        (fun i => (monomials i).polynomial) t.2)).sum=f := by
    dsimp only [terms]
    rw [List.map_map]
    calc
      (f.support.attach.toList.map (fun s => f.coeff s.val • Sum.elim
          (fun _ => (1 : MvPolynomial X ℚ)) (fun i => (monomials i).polynomial) (ref s))).sum =
          (f.support.attach.toList.map (fun s => MvPolynomial.monomial s.val (f.coeff s.val))).sum := by
        congr 1
        apply List.map_congr_left
        intro s hs
        rw [href]
        rw [MvPolynomial.smul_monomial]
        simp
      _ = ∑ s∈f.support,MvPolynomial.monomial s (f.coeff s) := by
        rw [Finset.sum_map_toList]
        exact Finset.sum_attach f.support (fun s => MvPolynomial.monomial s (f.coeff s))
      _ = f := MvPolynomial.support_sum_monomial_coeff f
  refine ⟨Q,(linearCombinationQuery_polynomial monomials terms).trans hterms,?_,?_⟩
  · exact Finset.card_erase_le
  · change (CircuitProgram.linearCombination (.inl ()) terms).gateCount=2*f.support.card+1
    rw [CircuitProgram.linearCombination_gateCount]
    simp [terms]

theorem bounded_polynomial_encoding_iff {D X : Type} [Fintype D] {Γ : Language D}
    (P : Instance Γ X) (label : D → ℚ) (hinj : Function.Injective label)
    {d : ℕ} (f : MvPolynomial X ℚ) (hdegree : f.totalDegree≤d) :
    ∃ Q : CircuitQuery X d,Q.polynomial=f ∧
      ((∃ v : EncodingValues Q,EncodedSatisfies P label Q v) ↔ f∉P.vanishingIdeal label) := by
  obtain ⟨Q,hQ,_,_⟩ := exists_polynomialCircuitQuery f hdegree
  exact ⟨Q,hQ,hQ ▸ Q.encoded_satisfiable_iff P label hinj⟩

end
end ImpDichotomy.Reduction.Homogeneous
