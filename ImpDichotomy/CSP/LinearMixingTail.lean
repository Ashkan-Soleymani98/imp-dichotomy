import ImpDichotomy.CSP.LinearMixingProblems
import ImpDichotomy.CSP.StructuralChainTails

/-!
# The genuine smaller tail problem in Zhuk 8.27

An actual three-constraint witness with its auxiliary left coordinate in
the first left domain constructs a new subdirect relation on that first
domain and its actual right image. The right chain is supplied by the
proved projected-chain theorem. A solution of this concrete smaller
problem is a solution of the original problem.
-/

namespace ImpDichotomy.CSP.AlgebraicReductions

open Algebra ScopedInstance

namespace LinearMixingProblem

variable {r s t : ℕ}

theorem exists_tail_problem (P : LinearMixingProblem r (s + 1) t)
    {z : (P.leftCarrier × P.rightCarrier) × (P.leftCarrier × P.rightCarrier)}
    (hz : z ∈ mixingWitnessRelation P.relation)
    (hzA : z.1.1 ∈ P.leftChain.stages (Fin.last (s + 2)))
    (hzB : z.1.2 ∈ P.rightChain.stages (Fin.last (t + 1)))
    (hzAux : z.2.1 ∈ P.leftChain.stages 1) :
    ∃ Q : LinearMixingProblem r s t, Q.Concludes → P.Concludes := by
  classical
  let R := P.relation
  have hR : IsSubuniverse (productOperation P.leftOperation P.rightOperation) R :=
    fun args hargs => P.compatible (fun i => (args i).1) (fun i => (args i).2) hargs
  letI : Fintype R := Fintype.ofFinite _
  let v := restrictedOperation hR
  have hv : IsSpecialWeakNearUnanimity v := restrictedOperation_isSpecialWeakNearUnanimity hR
    (productOperation_isSpecialWeakNearUnanimity P.leftSpecial P.rightSpecial)
  let l : OperationHom v P.leftOperation := ⟨fun q => q.val.1, fun _ => rfl⟩
  let q : OperationHom v P.rightOperation := ⟨fun q => q.val.2, fun _ => rfl⟩
  have hl : Function.Surjective l := fun a => by
    obtain ⟨b, hab⟩ := P.subdirect.1 a
    exact ⟨⟨(a, b), hab⟩, rfl⟩
  have hq : Function.Surjective q := fun b => by
    obtain ⟨a, hab⟩ := P.subdirect.2 b
    exact ⟨⟨(a, b), hab⟩, rfl⟩
  let C := l ⁻¹' P.leftChain.stages 1
  have hC : HasStructuralType (P.leftChain.kinds 0) v C :=
    (P.leftChain.firstType P.leftSpecial P.arity).preimage_of_surjective l hl hv P.arity
  letI : Fintype C := Fintype.ofFinite _
  letI : Fintype (P.leftChain.stages 1) := Fintype.ofFinite _
  letI : Fintype (q '' C) := Fintype.ofFinite _
  have hfinal : (C ∩ q ⁻¹' P.rightChain.stages (Fin.last (t + 1))).Nonempty :=
    ⟨⟨(z.2.1, z.1.2), hz.2.1⟩, hzAux, hzB⟩
  obtain ⟨T, hTstage, hTkind⟩ := exists_structural_projected_chain hv P.arity q hq hC
    P.rightChain hfinal
  let f : OperationHom (restrictedOperation (hC.closed hv))
      (restrictedOperation (P.leftChain.closed 1)) := {
    toFun := fun a => ⟨a.val.val.1, a.property⟩
    map_operation := fun _ => Subtype.ext rfl
  }
  let g : OperationHom (restrictedOperation (hC.closed hv))
      (restrictedOperation (q.image_isSubuniverse (hC.closed hv))) := {
    toFun := fun a => ⟨a.val.val.2, a.val, a.property, rfl⟩
    map_operation := fun _ => Subtype.ext rfl
  }
  have hf : Function.Surjective f := by
    intro a
    obtain ⟨b, hab⟩ := P.subdirect.1 a.val
    exact ⟨⟨⟨(a.val, b), hab⟩, a.property⟩, Subtype.ext rfl⟩
  have hg : Function.Surjective g := by
    intro b
    obtain ⟨a, ha, hab⟩ := b.property
    exact ⟨⟨a, ha⟩, Subtype.ext hab⟩
  have ha₁ : z.1.1 ∈ P.leftChain.stages 1 := P.leftChain.antitone (Fin.le_last _) hzA
  let a : P.leftChain.stages 1 := ⟨z.1.1, ha₁⟩
  let a' : P.leftChain.stages 1 := ⟨z.2.1, hzAux⟩
  let b : q '' C := ⟨z.1.2, ⟨(z.2.1, z.1.2), hz.2.1⟩, hzAux, rfl⟩
  let b' : q '' C := ⟨z.2.2, ⟨(z.2.1, z.2.2), hz.2.2⟩, hzAux, rfl⟩
  let Q : LinearMixingProblem r s t := {
    leftCarrier := P.leftChain.stages 1
    rightCarrier := q '' C
    leftFinite := inferInstance
    rightFinite := inferInstance
    leftOperation := restrictedOperation (P.leftChain.closed 1)
    rightOperation := restrictedOperation (q.image_isSubuniverse (hC.closed hv))
    leftSpecial := restrictedOperation_isSpecialWeakNearUnanimity _ P.leftSpecial
    rightSpecial := g.specialWnu_of_surjective hg
      (restrictedOperation_isSpecialWeakNearUnanimity _ hv)
    arity := P.arity
    relation := homSpanRelation f g
    compatible := homSpanRelation_compatible f g
    subdirect := homSpanRelation_subdirect f g hf hg
    leftChain := P.leftChain.tail P.leftSpecial P.arity
    rightChain := T
    leftLast := P.leftLast
    rightLast := (hTkind _).trans P.rightLast
    corner := by
      refine ⟨a, hzA, b, ?_, a', b', ?_, ?_, ?_⟩
      · rw [hTstage]
        exact hzB
      · exact ⟨⟨⟨(z.1.1, z.2.2), hz.1⟩, ha₁⟩, Subtype.ext rfl, Subtype.ext rfl⟩
      · exact ⟨⟨⟨(z.2.1, z.1.2), hz.2.1⟩, hzAux⟩, Subtype.ext rfl, Subtype.ext rfl⟩
      · exact ⟨⟨⟨(z.2.1, z.2.2), hz.2.2⟩, hzAux⟩, Subtype.ext rfl, Subtype.ext rfl⟩
    prefixWitness := by
      obtain ⟨x, hx, y, hy, hxy⟩ := P.prefixWitness
      have hx₁ : x ∈ P.leftChain.stages 1 := P.leftChain.antitone
        (show (1 : Fin (s + 3)) ≤ (Fin.last (s + 1)).castSucc from by
          change 1 ≤ s + 1
          omega) hx
      refine ⟨⟨x, hx₁⟩, hx, ⟨y, ⟨(x, y), hxy⟩, hx₁, rfl⟩, ?_, ?_⟩
      · rw [hTstage]
        exact hy
      · exact ⟨⟨⟨(x, y), hxy⟩, hx₁⟩, Subtype.ext rfl, Subtype.ext rfl⟩
  }
  refine ⟨Q, ?_⟩
  rintro ⟨x, hx, y, hy, a₀, hfx, hgy⟩
  have hy' : y.val ∈ P.rightChain.stages (Fin.last (t + 1)) := by
    rw [hTstage] at hy
    exact hy
  refine ⟨x.val, hx, y.val, hy', ?_⟩
  have heq : a₀.val.val = (x.val, y.val) :=
    Prod.ext (congrArg Subtype.val hfx) (congrArg Subtype.val hgy)
  rw [← heq]
  exact a₀.val.property

end LinearMixingProblem

end ImpDichotomy.CSP.AlgebraicReductions
