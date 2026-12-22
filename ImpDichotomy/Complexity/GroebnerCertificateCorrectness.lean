import ImpDichotomy.Complexity.MachineGroebnerCertificate
import ImpDichotomy.Complexity.IndexedRowSpanWitness
import ImpDichotomy.Complexity.PairProjectionQueryCorrectness

/-! # The actual multiplier output satisfies the polynomial identity

Flattened candidate coefficients are transported through the explicit
product-index equivalence. Grouping discards every inadmissible zero-row
coefficient and returns genuine sparse h_i with deg(h_i*g_i) bounded by d.
-/

namespace ImpDichotomy.Complexity.GroebnerCertificateMachine

open Algorithm LinearAlgebra MonomialMatrixMachine SparseCoefficientMachine OrderedPolynomialCoordinates

variable {n d M L : ℕ}

def candidateFamily (e : Fin M ≃ BoundedMonomial (Fin n) d) (gs : Fin L → SparsePolynomial (Fin n) d)
    (p : Fin (L*M)) : SparsePolynomial (Fin n) (d+d) :=
  PolynomialMultiplesMachine.guarded e (gs (finProdFinEquiv.symm p).1) (e (finProdFinEquiv.symm p).2)

theorem candidateList_eq (e : Fin M ≃ BoundedMonomial (Fin n) d) (gs : Fin L → SparsePolynomial (Fin n) d) :
    PolynomialMultiplesMachine.typedMultiples e (List.ofFn gs)=List.ofFn (candidateFamily e gs) := by
  simpa only [PolynomialMultiplesMachine.typedMultiples,List.product,List.map_flatMap,List.map_ofFn,Function.comp_def,candidateFamily] using
    PairProjectionMachine.product_map_ofFn gs (fun i => e i) (fun pair => PolynomialMultiplesMachine.guarded e pair.1 pair.2)

theorem candidate_degree (e : Fin M ≃ BoundedMonomial (Fin n) d) (gs : Fin L → SparsePolynomial (Fin n) d)
    (hg : ∀ i,(gs i).toMvPolynomial≠0) (p : Fin (L*M)) : (candidateFamily e gs p).toMvPolynomial.totalDegree≤d := by
  rw [candidateFamily,PolynomialMultiplesMachine.guarded_polynomial e _ (hg _)]
  split_ifs with h
  · apply (MvPolynomial.totalDegree_mul _ _).trans
    rw [MvPolynomial.totalDegree_monomial _ one_ne_zero]
    exact h
  · simp

noncomputable def coefficientFamily (e : Fin M ≃ BoundedMonomial (Fin n) d) (gs : Fin L → SparsePolynomial (Fin n) d)
    (p : Fin (L*M)) : Row M := coefficientVector e (candidateFamily e gs p).toMvPolynomial

theorem rowInput_canonical (e : Fin M ≃ BoundedMonomial (Fin n) d)
    (gs : Fin L → SparsePolynomial (Fin n) d) (q : SparsePolynomial (Fin n) d) :
    rowInput d (q.terms.map IndexedPolynomialMachine.prepareTerm,
      (List.ofFn (fun i => (gs i).terms.map IndexedPolynomialMachine.prepareTerm),catalogue e))=
      (List.replicate M (),((List.ofFn (coefficientFamily e gs)).map RationalRowMachine.canonicalRow,
        RationalRowMachine.canonicalRow (coefficientVector e q.toMvPolynomial))) := by
  have hg : List.ofFn (fun i => (gs i).terms.map IndexedPolynomialMachine.prepareTerm)=
      (List.ofFn gs).map (fun g => g.terms.map IndexedPolynomialMachine.prepareTerm) := by simp only [List.map_ofFn,Function.comp_def]
  rw [rowInput,hg,← PolynomialMultiplesMachine.typedMultiples_erased e (List.ofFn gs),candidateList_eq]
  apply Prod.ext
  · simp only [catalogue,List.map_ofFn,← List.ofFn_const]
  · apply Prod.ext
    · simp only [SparseCoefficientMachine.matrix,List.map_ofFn,Function.comp_def,row_erased,coefficientFamily]
    · exact row_erased e q

theorem certificate_sound (e : Fin M ≃ BoundedMonomial (Fin n) d)
    (gs : Fin L → SparsePolynomial (Fin n) d) (hg : ∀ i,(gs i).toMvPolynomial≠0) (q : SparsePolynomial (Fin n) d)
    (h : (certificate d (q.terms.map IndexedPolynomialMachine.prepareTerm,
      (List.ofFn (fun i => (gs i).terms.map IndexedPolynomialMachine.prepareTerm),catalogue e))).1=true) :
    ∃ hs : Fin L → SparsePolynomial (Fin n) d,
      certificate d (q.terms.map IndexedPolynomialMachine.prepareTerm,
        (List.ofFn (fun i => (gs i).terms.map IndexedPolynomialMachine.prepareTerm),catalogue e))=
          (true,List.ofFn (fun i => (hs i).terms.map IndexedPolynomialMachine.prepareTerm)) ∧
      q.toMvPolynomial=∑ i : Fin L,(hs i).toMvPolynomial*(gs i).toMvPolynomial ∧
      ∀ i,((hs i).toMvPolynomial*(gs i).toMvPolynomial).totalDegree≤d := by
  have hflag : (RowSpanWitnessMachine.solve (List.replicate M (),
      ((List.ofFn (coefficientFamily e gs)).map RationalRowMachine.canonicalRow,
        RationalRowMachine.canonicalRow (coefficientVector e q.toMvPolynomial)))).1=true := by
    change (RowSpanWitnessMachine.solve (rowInput d _)).1=true at h
    rwa [rowInput_canonical] at h
  obtain ⟨c,hout,hcomb⟩:=RowSpanWitnessMachine.solve_ofFn_sound (coefficientFamily e gs) (coefficientVector e q.toMvPolynomial) hflag
  have hcoeff : coefficients d (q.terms.map IndexedPolynomialMachine.prepareTerm,
      (List.ofFn (fun i => (gs i).terms.map IndexedPolynomialMachine.prepareTerm),catalogue e))=
        (true,List.ofFn (fun j => RationalCoefficient.ofRat (c j))) := by
    rw [coefficients,rowInput_canonical]
    exact hout
  let hs : Fin L → SparsePolynomial (Fin n) d := fun i => GroebnerCoefficientGroupMachine.multiplier e (gs i) (fun j => c (finProdFinEquiv (i,j)))
  refine ⟨hs,?_,?_,fun i => GroebnerCoefficientGroupMachine.multiplier_product_degree e (gs i) (hg i) _⟩
  · rw [certificate,hcoeff]
    apply Prod.ext
    · rfl
    · exact GroebnerCoefficientGroupMachine.group_canonical e gs hg c
  · apply GroebnerCoefficientGroupMachine.grouped_identity e gs hg c
    have hp (p : Fin (L*M)) : polynomialMap e (coefficientFamily e gs p)=(candidateFamily e gs p).toMvPolynomial :=
      polynomialMap_coefficientVector e _ (candidate_degree e gs hg p)
    have hq := polynomialMap_coefficientVector e q.toMvPolynomial (SparsePolynomial.totalDegree_toMvPolynomial_le q)
    have hm:=congrArg (polynomialMap e) hcomb
    rw [map_sum] at hm
    simp only [map_smul,hp,hq] at hm
    rw [← finProdFinEquiv.sum_comp,Fintype.sum_prod_type] at hm
    simpa only [candidateFamily,Equiv.symm_apply_apply] using hm.symm

theorem certificate_flag_iff (e : Fin M ≃ BoundedMonomial (Fin n) d) (I : Ideal (MvPolynomial (Fin n) ℚ))
    (gs : Fin L → SparsePolynomial (Fin n) d)
    (hgs : ∀ f : MvPolynomial (Fin n) ℚ, f ∈ (List.ofFn gs).map SparsePolynomial.toMvPolynomial ↔
      f ∈ Groebner.reducedGroebnerSet MonomialOrder.degLex I ∧ f.totalDegree≤d) (q : SparsePolynomial (Fin n) d) :
    (certificate d (q.terms.map IndexedPolynomialMachine.prepareTerm,
      (List.ofFn (fun i => (gs i).terms.map IndexedPolynomialMachine.prepareTerm),catalogue e))).1=true ↔ q.toMvPolynomial ∈ I := by
  have hg (i : Fin L) : (gs i).toMvPolynomial≠0 :=
    ((hgs _).mp (List.mem_map.mpr ⟨gs i,List.mem_ofFn.mpr ⟨i,rfl⟩,rfl⟩)).1.2.1
  have hs : Submodule.span ℚ {f | f ∈ (List.ofFn (candidateFamily e gs)).map SparsePolynomial.toMvPolynomial}=
      Groebner.truncatedIdealSpace I d := by
    rw [← candidateList_eq]
    exact PolynomialMultiplesMachine.typedMultiples_span e I (List.ofFn gs) hgs
  have hd (p : SparsePolynomial (Fin n) (d+d)) (hp : p ∈ List.ofFn (candidateFamily e gs)) : p.toMvPolynomial.totalDegree≤d := by
    obtain ⟨i,rfl⟩:=List.mem_ofFn.mp hp
    exact candidate_degree e gs hg i
  change (RowSpanWitnessMachine.solve (rowInput d _)).1=true ↔ _
  rw [rowInput_canonical,RowSpanWitnessMachine.solve_flag_iff]
  have hc:=GroebnerMembershipMachine.coefficient_mem_rows_iff e (List.ofFn (candidateFamily e gs)) hd
    q.toMvPolynomial (SparsePolynomial.totalDegree_toMvPolynomial_le q)
  have hleft : (List.ofFn (candidateFamily e gs)).map (fun p => coefficientVector e p.toMvPolynomial)=
      List.ofFn (coefficientFamily e gs) := by rw [List.map_ofFn]; rfl
  rw [hleft] at hc
  rw [hc,hs]
  exact ⟨fun h => h.1,fun h => ⟨h,SparsePolynomial.totalDegree_toMvPolynomial_le q⟩⟩

end ImpDichotomy.Complexity.GroebnerCertificateMachine
