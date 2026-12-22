import ImpDichotomy.CSP.LinearMixingTail
import ImpDichotomy.CSP.StructuralRectangleChains
import ImpDichotomy.CSP.StructuralChainReindex
import ImpDichotomy.CSP.LinearCornerSquares

/-!
# The genuine shorter pair-chart problem in Zhuk 8.27

When both first steps are linear, the actual three-constraint relation is
restricted to those first steps. Its two pair projections are actual image
algebras. The left rectangle chain descends through a saturated image; the
right one-step restriction is the inverse image of the actual first linear
subuniverse. Solving this concrete shorter problem supplies the auxiliary
witness needed by the tail construction. No mixing theorem is assumed.
-/

namespace ImpDichotomy.CSP.AlgebraicReductions

open Algebra ScopedInstance

namespace LinearMixingProblem

variable {r s t : ℕ}

theorem exists_linear_head_problem (P : LinearMixingProblem r (s + 1) t)
    (hfirstA : P.leftChain.kinds 0 = .linear) (hfirstB : P.rightChain.kinds 0 = .linear) :
    ∃ Q : LinearMixingProblem r (s + t) 0, Q.Concludes →
      ∃ z ∈ mixingWitnessRelation P.relation,
        z.1.1 ∈ P.leftChain.stages (Fin.last (s + 2)) ∧
        z.1.2 ∈ P.rightChain.stages (Fin.last (t + 1)) ∧ z.2.1 ∈ P.leftChain.stages 1 := by
  classical
  let H := mixingWitnessRelation P.relation
  letI : Fintype H := Fintype.ofFinite _
  let v := restrictedOperation (mixingWitnessRelation_closed P.compatible)
  have hv : IsSpecialWeakNearUnanimity v := restrictedOperation_isSpecialWeakNearUnanimity _
    (productOperation_isSpecialWeakNearUnanimity
      (productOperation_isSpecialWeakNearUnanimity P.leftSpecial P.rightSpecial)
      (productOperation_isSpecialWeakNearUnanimity P.leftSpecial P.rightSpecial))
  let L := P.leftChain.preimage (mixingLeftHom P.compatible)
    (mixingLeftHom_surjective P.compatible P.subdirect) hv P.arity
  let M := P.rightChain.preimage (mixingRightHom P.compatible)
    (mixingRightHom_surjective P.compatible P.subdirect) hv P.arity
  obtain ⟨a, ha, b, hb, a', b', h₁, h₂, h₃⟩ := P.corner
  have ha₁ : a ∈ P.leftChain.stages 1 := P.leftChain.antitone (Fin.le_last _) ha
  have hb₁ : b ∈ P.rightChain.stages 1 := P.rightChain.antitone (Fin.le_last _) hb
  have hA₁ : IsLinearSubuniverse P.leftOperation (P.leftChain.stages 1) := by
    have h := P.leftChain.firstType P.leftSpecial P.arity
    rw [hfirstA] at h
    exact h
  have hB₁ : IsLinearSubuniverse P.rightOperation (P.rightChain.stages 1) := by
    have h := P.rightChain.firstType P.rightSpecial P.arity
    rw [hfirstB] at h
    exact h
  obtain ⟨x, hx, y, hy, hxy, hxb', ha'y⟩ := linear_three_corner_square
    P.leftSpecial.1.1 P.rightSpecial.1.1 P.arity P.compatible hA₁ hB₁ ha₁ hb₁ h₁ h₂ h₃
  have hcorner : (L.stages (Fin.last (s + 2)) ∩ M.stages (Fin.last (t + 1))).Nonempty :=
    ⟨⟨((a, b), (a', b')), h₁, h₂, h₃⟩, ha, hb⟩
  obtain ⟨U, hUleft, hUright, hKleft, hKright⟩ :=
    exists_structural_rectangle_tail L M hv P.arity hcorner
  let K := rectangleTailCarrier L M
  letI : Fintype K := Fintype.ofFinite _
  have hwK : IsSpecialWeakNearUnanimity (rectangleTailOperation L M) :=
    restrictedOperation_isSpecialWeakNearUnanimity _
      (restrictedOperation_isSpecialWeakNearUnanimity (M.closed 1) hv)
  let f : OperationHom (rectangleTailOperation L M)
      (productOperation P.leftOperation P.rightOperation) :=
    ⟨fun k => k.val.val.val.1, fun _ => rfl⟩
  let g : OperationHom (rectangleTailOperation L M)
      (productOperation P.leftOperation P.rightOperation) :=
    ⟨fun k => k.val.val.val.2, fun _ => rfl⟩
  letI : Fintype (f '' Set.univ) := Fintype.ofFinite _
  letI : Fintype (g '' Set.univ) := Fintype.ofFinite _
  let k₀ : K := ⟨⟨⟨((a, b), (a', b')), h₁, h₂, h₃⟩, hb₁⟩, ha₁⟩
  let k₁ : K := ⟨⟨⟨((x, y), (a', b')), hxb', ha'y, h₃⟩, hy⟩, hx⟩
  let k₂ : K := ⟨⟨⟨((x, y), (x, b')), hxb', hxy, hxb'⟩, hy⟩, hx⟩
  have hUfinal : U.stages (Fin.last (s + 1 + t)) =
      {k : K | (f k).1 ∈ P.leftChain.stages (Fin.last (s + 2)) ∧
        (f k).2 ∈ P.rightChain.stages (Fin.last (t + 1))} := hUright (Fin.last t)
  have hk₀ : k₀ ∈ U.stages (Fin.last (s + 1 + t)) := by rw [hUfinal]; exact ⟨ha, hb⟩
  have hsat : ∀ i, ∀ k ∈ U.stages i, ∀ l, f.imageHom k = f.imageHom l → l ∈ U.stages i := by
    intro i k hk l hkl
    have heq : f k = f l := congrArg Subtype.val hkl
    by_cases hi : i.val ≤ s + 1
    · let j : Fin (s + 2) := ⟨i.val, by omega⟩
      have hindex : (⟨j.val, by omega⟩ : Fin (s + 1 + t + 1)) = i := Fin.ext rfl
      have hstage := hUleft j
      rw [hindex] at hstage
      rw [hstage] at hk ⊢
      change (f l).1 ∈ P.leftChain.stages j.succ
      change (f k).1 ∈ P.leftChain.stages j.succ at hk
      rw [← heq]
      exact hk
    · let j : Fin (t + 1) := ⟨i.val - (s + 1), by omega⟩
      have hindex : (⟨s + 1 + j.val, by omega⟩ : Fin (s + 1 + t + 1)) = i :=
        Fin.ext (show s + 1 + (i.val - (s + 1)) = i.val by omega)
      have hstage := hUright j
      rw [hindex] at hstage
      rw [hstage] at hk ⊢
      change (f l).1 ∈ P.leftChain.stages (Fin.last (s + 2)) ∧
        (f l).2 ∈ P.rightChain.stages j.succ
      change (f k).1 ∈ P.leftChain.stages (Fin.last (s + 2)) ∧
        (f k).2 ∈ P.rightChain.stages j.succ at hk
      rw [← heq]
      exact hk
  let V := U.image hwK P.arity f.imageHom f.imageHom_surjective ⟨k₀, hk₀⟩ hsat
  have hlen : s + 1 + t = s + t + 1 := by omega
  let V' := V.castLength hlen
  have hVfinal : V'.stages (Fin.last (s + t + 1)) = V.stages (Fin.last (s + 1 + t)) :=
    V.castLength_stages hlen _ _ (show s + 1 + t = s + t + 1 by omega)
  have hVlast : V'.kinds (Fin.last (s + t)) = .linear := by
    let i : Fin (s + 1 + t) := ⟨s + t, by omega⟩
    rw [V.castLength_kinds hlen i (Fin.last (s + t)) rfl]
    change U.kinds i = .linear
    by_cases ht : t = 0
    · subst t
      exact (hKleft (Fin.last s)).trans P.leftLast
    · let j : Fin t := ⟨t - 1, by omega⟩
      have hindex : (⟨s + 1 + j.val, by omega⟩ : Fin (s + 1 + t)) = i :=
        Fin.ext (show s + 1 + (t - 1) = s + t by omega)
      rw [← hindex, hKright j]
      have hj : j.succ = Fin.last t := Fin.ext (show t - 1 + 1 = t by omega)
      rw [hj]
      exact P.rightLast
  let aux : OperationHom g.imageOperation P.leftOperation := ⟨fun q => q.val.1, fun _ => rfl⟩
  have hAux : IsLinearSubuniverse g.imageOperation {q | q.val.1 ∈ P.leftChain.stages 1} :=
    hA₁.preimage aux P.arity
  have hwG := g.imageHom.specialWnu_of_surjective g.imageHom_surjective hwK
  let W := StructuralChain.single hwG P.arity (kind := .linear) hAux
  let Q : LinearMixingProblem r (s + t) 0 := {
    leftCarrier := f '' Set.univ
    rightCarrier := g '' Set.univ
    leftFinite := inferInstance
    rightFinite := inferInstance
    leftOperation := f.imageOperation
    rightOperation := g.imageOperation
    leftSpecial := f.imageHom.specialWnu_of_surjective f.imageHom_surjective hwK
    rightSpecial := hwG
    arity := P.arity
    relation := homSpanRelation f.imageHom g.imageHom
    compatible := homSpanRelation_compatible _ _
    subdirect := homSpanRelation_subdirect _ _ f.imageHom_surjective g.imageHom_surjective
    leftChain := V'
    rightChain := W
    leftLast := hVlast
    rightLast := rfl
    corner := by
      refine ⟨f.imageHom k₀, ?_, g.imageHom k₂, hx, f.imageHom k₁, g.imageHom k₁, ?_, ?_, ?_⟩
      · rw [hVfinal]
        exact ⟨k₀, hk₀, rfl⟩
      · exact ⟨k₀, rfl, Subtype.ext rfl⟩
      · exact ⟨k₂, Subtype.ext rfl, rfl⟩
      · exact ⟨k₁, rfl, rfl⟩
    prefixWitness := by
      have hlast : f.imageHom k₀ ∈ V'.stages (Fin.last (s + t + 1)) := by
        rw [hVfinal]
        exact ⟨k₀, hk₀, rfl⟩
      refine ⟨f.imageHom k₀, V'.antitone (Fin.le_last _) hlast,
        g.imageHom k₀, ?_, k₀, rfl, rfl⟩
      change g.imageHom k₀ ∈ W.stages 0
      rw [W.initial]
      trivial
  }
  refine ⟨Q, ?_⟩
  rintro ⟨d, hd, e, he, k, hkd, hke⟩
  rw [hVfinal] at hd
  obtain ⟨l, hl, hld⟩ := hd
  have hk : k ∈ U.stages (Fin.last (s + 1 + t)) :=
    hsat _ l hl k (hld.trans hkd.symm)
  rw [hUfinal] at hk
  have hkAux : (g k).1 ∈ P.leftChain.stages 1 := by
    have heAux : e.val.1 ∈ P.leftChain.stages 1 := he
    have hraw : g k = e.val := congrArg Subtype.val hke
    rw [hraw]
    exact heAux
  exact ⟨k.val.val.val, k.val.val.property, hk.1, hk.2, hkAux⟩

end LinearMixingProblem

end ImpDichotomy.CSP.AlgebraicReductions
