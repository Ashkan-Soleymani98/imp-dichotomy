import ImpDichotomy.CSP.PartialSolutionChains
import ImpDichotomy.CSP.NonlinearMixedFamilies

/-!
# Nonlinear strategy propagation on actual solution relations

This proves the nonabsorbing appended-reduction case of Zhuk Theorem 8.26
when the history is nonlinear. All intermediate subdirectness premises
refer to the actual fully restricted solution relation. Their tuples
explicitly witness every guarded transport; no empty intersection is
silently assigned a central certificate. The existential coordinates of
the partial solution chain are allowed to lose subdirectness.
-/

namespace ImpDichotomy.CSP.AlgebraicReductions

open Algebra Relations ScopedInstance

variable {I : Type} {A : I → Type} {r n : ℕ}

theorem UniformNonlinearFamily.coordinate
    {kind : ReductionKind} {v : ∀ i, (Fin r → A i) → A i} {C : ∀ i, Set (A i)}
    (hC : UniformNonlinearFamily kind v C) (i : I) : HasNonlinearType kind (v i) (C i) := by
  cases kind with
  | absorbing =>
      obtain ⟨hclosed, term, hterm⟩ := hC
      exact ⟨Set.subset_univ _, isSubuniverse_univ _, hclosed i, term, hterm i⟩
  | central => exact hC i
  | pc => exact hC i
  | linear => exact hC.elim

namespace NonlinearDomainChain

variable {v : ∀ i, (Fin r → A i) → A i} (S : NonlinearDomainChain v n)

theorem domains_antitone (i j : Fin (n + 1)) (hij : i ≤ j) :
    ∀ q, S.domains j q ⊆ S.domains i q := by
  induction j using Fin.induction with
  | zero =>
      have heq : i = 0 := Fin.ext (by
        have hle : i.val ≤ 0 := hij
        change i.val = 0
        omega)
      subst i
      exact fun _ => Set.Subset.rfl
  | succ j ih =>
      by_cases heq : i = j.succ
      · subst i
        exact fun _ => Set.Subset.rfl
      · have hle : i ≤ j.castSucc := by
          have hne : i.val ≠ j.succ.val := fun h => heq (Fin.ext h)
          change i.val ≤ j.val
          have hbound : i.val ≤ j.val + 1 := hij
          change i.val ≠ j.val + 1 at hne
          omega
        exact fun q => (S.subset j q).trans (ih hle q)

end NonlinearDomainChain

variable [Fintype I] [∀ i, Fintype (A i)]

theorem nonlinear_strategy_partial_intersection
    (v : ∀ i, (Fin r → A i) → A i) (hv : ∀ i, IsSpecialWeakNearUnanimity (v i))
    (hr : 2 ≤ r) (S : NonlinearDomainChain v (n + 1))
    {R : Set (∀ i, A i)} (hR : IsSubuniverse (Relations.productOperation v) R)
    (free : Finset I)
    (hne : ∀ j, ∃ row ∈ R, ∀ q, row q ∈ S.domains j q)
    (hsub : ∀ j i, ∀ a ∈ S.domains j i,
      ∃ row ∈ R, (∀ q, row q ∈ S.domains j q) ∧ row i = a)
    {kind : ReductionKind} (U : ∀ i, Set (A i))
    (hU : UniformNonlinearFamily kind
      (fun i => restrictedOperation (S.closed (Fin.last (n + 1)) i))
      (fun i => {a : S.domains (Fin.last (n + 1)) i | a.val ∈ U i}))
    (hkind : kind ≠ .absorbing)
    (hUne : ∀ i ∈ free, (U i).Nonempty)
    (hUsub : ∀ i, U i ⊆ S.domains (Fin.last (n + 1)) i)
    (hprojection : ∃ row ∈ R, ∀ i ∈ free, row i ∈ U i) :
    ∃ row ∈ R, (∀ q, row q ∈ S.domains (0 : Fin (n + 1)).succ q) ∧
      ∀ i ∈ free, row i ∈ U i := by
  classical
  let last := Fin.last (n + 1)
  let first := (0 : Fin (n + 1)).succ
  have hfirstLast : first ≤ last := by exact Fin.le_last _
  let T := S.partialChain hv hR free hne hsub
  let wR := restrictedOperation hR
  have hwR : IsSpecialWeakNearUnanimity wR :=
    restrictedOperation_isSpecialWeakNearUnanimity hR (productOperation_special v hv)
  let C : Set R := {row | ∀ i, i ∉ free → row.val i ∈ S.domains first i}
  let bound := {i : I // i ∉ free}
  let f : ∀ i : bound, OperationHom wR
      (restrictedOperation (S.closed 0 i.val)) := fun i =>
    { toFun := fun row => ⟨row.val i.val, by rw [S.initial]; trivial⟩
      map_operation := fun _ => Subtype.ext rfl }
  have hf : ∀ i : bound, Function.Surjective (f i) := by
    intro i a
    obtain ⟨row, hrow, _, hrowi⟩ := hsub 0 i.val a.val a.property
    exact ⟨⟨row, hrow⟩, Subtype.ext hrowi⟩
  let Ctarget := fun i : bound =>
    {a : S.domains 0 i.val | a.val ∈ S.domains first i.val}
  have hCtarget : UniformNonlinearFamily (S.kinds 0)
      (fun i : bound => restrictedOperation (S.closed 0 i.val)) Ctarget :=
    (S.step 0).reindex Subtype.val
  have hCtargetNe : ∃ row, ∀ i : bound, f i row ∈ Ctarget i := by
    obtain ⟨row, hrow, hrowS⟩ := hne first
    exact ⟨⟨row, hrow⟩, fun i => hrowS i.val⟩
  have hC : HasNonlinearType (S.kinds 0) wR C := by
    have h := hCtarget.preimage_of_nonempty hwR _ f hf Ctarget hCtargetNe
    have heq : {row | ∀ i : bound, f i row ∈ Ctarget i} = C := by
      ext row
      exact ⟨fun h i hi => h ⟨i, hi⟩, fun h i => h i.val i.property⟩
    exact heq ▸ h
  have hCne : (C ∩ T.stages last).Nonempty := by
    obtain ⟨row, hrow, hrowS⟩ := hne last
    refine ⟨⟨row, hrow⟩, ?_, ?_⟩
    · intro i _
      exact S.domains_antitone first last hfirstLast i (hrowS i)
    · exact fun i _ => hrowS i
  letI : Fintype R := Fintype.ofFinite R
  have hCfinal := T.transport_of_nonempty hwR hC last hCne
  have hwFinal := restrictedOperation_isSpecialWeakNearUnanimity (T.closed last) hwR
  let B : free → Set (T.stages last) := fun i => {row | row.val.val i.val ∈ U i.val}
  have hB (i : free) : HasNonlinearType kind (restrictedOperation (T.closed last)) (B i) := by
    have hcoord := hU.coordinate i.val
    exact hcoord.preimage_of_surjective (S.partialCoordinateHom hR free last i)
      (S.partialCoordinateHom_surjective hR free last (hsub last) i) hwFinal
  have hBne : ∃ row, ∀ i : free, row ∈ B i := by
    obtain ⟨row, hrow, hrowU⟩ := hprojection
    exact ⟨⟨⟨row, hrow⟩, fun i hi => hUsub i (hrowU i hi)⟩,
      fun i => hrowU i.val i.property⟩
  have hCfinalNe : ({row : T.stages last | row.val ∈ C}).Nonempty := by
    obtain ⟨row, hrowC, hrowS⟩ := hCne
    exact ⟨⟨row, hrowS⟩, hrowC⟩
  have hpair (i : free) : (B i ∩ {row : T.stages last | row.val ∈ C}).Nonempty := by
    obtain ⟨a, ha⟩ := hUne i.val i.property
    obtain ⟨row, hrow, hrowS, hrowi⟩ := hsub last i.val a (hUsub i.val ha)
    refine ⟨⟨⟨row, hrow⟩, fun q _ => hrowS q⟩, ?_, ?_⟩
    · change row i.val ∈ U i.val
      exact hrowi.symm ▸ ha
    · intro q _
      exact S.domains_antitone first last hfirstLast q (hrowS q)
  letI : Fintype (T.stages last) := Fintype.ofFinite _
  obtain ⟨row, hrowC, hrowB⟩ := nonlinear_mixed_family_intersection_nonempty hwFinal hr
    B {row : T.stages last | row.val ∈ C} hB hCfinal hkind hBne hCfinalNe hpair
  refine ⟨row.val.val, row.val.property, ?_, ?_⟩
  · intro q
    by_cases hq : q ∈ free
    · exact S.domains_antitone first last hfirstLast q (hUsub q (hrowB ⟨q, hq⟩))
    · exact hrowC q hq
  · intro i hi
    exact hrowB ⟨i, hi⟩

end ImpDichotomy.CSP.AlgebraicReductions
