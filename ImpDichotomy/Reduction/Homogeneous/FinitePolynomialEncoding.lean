import ImpDichotomy.Reduction.Homogeneous.FiniteInstanceCompiler
import ImpDichotomy.Reduction.Homogeneous.PolynomialCircuitPresentation

/-! # Literal finite ADD-only instances for bounded-degree nonmembership

This is the semantic finite-instance compiler. The finite renumbering in
this module does not assert a binary-time certificate; the executable
numbered writer is a separate construction.
-/

namespace ImpDichotomy.Reduction.Homogeneous

noncomputable section

def RationalInstance.relabel {Λ : RationalLanguage} {X Y : Type} (P : RationalInstance Λ X)
    (e : X ≃ Y) : RationalInstance Λ Y :=
  ⟨P.constraints.map (fun c => ⟨c.symbol,e ∘ c.scope⟩)⟩

theorem RationalInstance.mem_solutions_relabel {Λ : RationalLanguage} {X Y : Type}
    (P : RationalInstance Λ X) (e : X ≃ Y) (φ : Y → ℚ) :
    φ∈(P.relabel e).Solutions ↔ φ ∘ e∈P.Solutions := by
  simp only [RationalInstance.Solutions,Set.mem_setOf_eq,RationalInstance.relabel,List.forall_mem_map]
  rfl

theorem RationalInstance.relabel_satisfiable_iff {Λ : RationalLanguage} {X Y : Type}
    (P : RationalInstance Λ X) (e : X ≃ Y) : (P.relabel e).Solutions.Nonempty ↔ P.Solutions.Nonempty := by
  constructor
  · rintro ⟨φ,hφ⟩
    exact ⟨φ ∘ e,(P.mem_solutions_relabel e φ).mp hφ⟩
  · rintro ⟨φ,hφ⟩
    refine ⟨φ ∘ e.symm,(P.mem_solutions_relabel e _).mpr ?_⟩
    simpa only [Function.comp_def,Equiv.symm_apply_apply] using hφ

namespace FiniteInstanceCompiler

variable {D X : Type} [Fintype D] [Fintype X] {Γ : Language D} {d : ℕ}

theorem variable_count (Q : CircuitQuery X d) :
    Fintype.card (Variables Q)=2+Fintype.card X+Q.monomialCount+Q.gateCount+
      Q.gateCount*AdditionCircuitCompiler.capacity Q.circuit := by
  simp only [Variables,AdditionCircuitCompiler.Var,AdditionCircuitCompiler.Core,
    Fintype.card_sum,Fintype.card_prod,Fintype.card_unit,Fintype.card_fin]
  omega

theorem bounded_polynomial_encoding (P : Instance Γ X) (label : D → ℚ) (hinj : Function.Injective label)
    (f : MvPolynomial X ℚ) (hdegree : f.totalDegree≤d) :
    ∃ Q : CircuitQuery X d,Q.polynomial=f ∧ Q.monomialCount≤f.support.card ∧
      Q.gateCount=2*f.support.card+1 ∧
      ((compile P label Q).Solutions.Nonempty ↔ f∉P.vanishingIdeal label) := by
  obtain ⟨Q,hQ,hm,hg⟩:=exists_polynomialCircuitQuery f hdegree
  exact ⟨Q,hQ,hm,hg,hQ ▸ satisfiable_iff_nonmembership P label hinj Q⟩

theorem exists_numbered_nonmembership_instance (P : Instance Γ X) (label : D → ℚ)
    (hinj : Function.Injective label) (f : MvPolynomial X ℚ) (hdegree : f.totalDegree≤d) :
    ∃ n : ℕ,∃ S : RationalInstance (fixedLanguage Γ d label) (Fin n),
      S.Solutions.Nonempty ↔ f∉P.vanishingIdeal label := by
  obtain ⟨Q,hQ,_,_,hsat⟩:=bounded_polynomial_encoding P label hinj f hdegree
  let e:=Fintype.equivFin (Variables Q)
  exact ⟨_,(compile P label Q).relabel e,((compile P label Q).relabel_satisfiable_iff e).trans hsat⟩

end FiniteInstanceCompiler
end
end ImpDichotomy.Reduction.Homogeneous
