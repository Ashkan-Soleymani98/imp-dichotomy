import ImpDichotomy.CSP.PCBinaryFactors
import ImpDichotomy.CSP.MinimalPCClasses
import ImpDichotomy.CSP.SaturatedPCImages
import ImpDichotomy.CSP.CongruenceSuccessors

/-!
# PC reductions meet the required irreducible-congruence fiber

Use the literal image in the exceptional congruence quotient and every
PC quotient in the finite presentation of the reduced domain. The proved
PC subdirect-product theorem reduces membership to binary projections.
A functional exceptional/PC projection makes the congruences comparable;
its proper inclusion contains the chosen stable cover. Full projections
impose no restriction. No PC-kernel comparability dichotomy is assumed.
-/

namespace ImpDichotomy.CSP.AlgebraicReductions

open Algebra Relations

theorem chosenStableCover_pc_class_lift
    {D : Type} [Finite D] {k : ℕ} {w : (Fin k → D) → D}
    (hw : IsSpecialWeakNearUnanimity w) (hnc : NoProperCenter w)
    (c : OperationCongruence w) (hc : IsIrreducibleCongruence c)
    (hnotpc : ¬PolynomiallyComplete c.quotientOperation)
    (d : OperationCongruence w) (hd : IsPCCongruence d)
    (a base : D) (hpair : (a,base) ∈ chosenStableCover hc) :
    ∃ b : D,c.setoid.r base b ∧ d.setoid.r a b := by
  classical
  letI : Fintype (Quotient d.setoid) := Fintype.ofFinite _
  let T : Set (Quotient c.setoid × Quotient d.setoid) :=
    {p | ∃ b : D,c.quotientHom b=p.1 ∧ d.quotientHom b=p.2}
  have hT : CompatibleRelation c.quotientOperation d.quotientOperation T := by
    intro x y hxy
    choose b hbC hbD using hxy
    refine ⟨w b,?_,?_⟩
    · rw [c.quotientHom.map_operation]
      exact congrArg c.quotientOperation (funext hbC)
    · rw [d.quotientHom.map_operation]
      exact congrArg d.quotientOperation (funext hbD)
  have hsub : IsSubdirect T := by
    constructor
    · intro x
      obtain ⟨b,hb⟩ := c.quotientHom_surjective x
      exact ⟨d.quotientHom b,b,hb,rfl⟩
    · intro x
      obtain ⟨b,hb⟩ := d.quotientHom_surjective x
      exact ⟨c.quotientHom b,b,rfl,hb⟩
  have hncC : NoProperCenter c.quotientOperation :=
    hnc.image_of_surjective hw c.quotientHom c.quotientHom_surjective
  rcases pc_right_subdirect_functional_or_full
      (c.quotientOperation_isSpecialWeakNearUnanimity hw)
      (d.quotientOperation_isSpecialWeakNearUnanimity hw) hd.1 hd.2.1 hncC hT hsub with hfun | hfull
  · have hle : c ≤ d := by
      intro x y hxy
      have hx : (c.quotientHom x,d.quotientHom x) ∈ T := ⟨x,rfl,rfl⟩
      have hy : (c.quotientHom x,d.quotientHom y) ∈ T :=
        ⟨y,(Quotient.sound hxy).symm,rfl⟩
      exact Quotient.exact ((hfun (c.quotientHom x)).unique hx hy)
    have hne : c ≠ d := by
      intro heq
      apply hnotpc
      exact heq ▸ hd.1
    have hlt : c < d := lt_iff_le_and_ne.mpr ⟨hle,hne⟩
    exact ⟨base,c.setoid.refl base,chosenStableCover_subset_congruence hc hlt hpair⟩
  · have hmem : (c.quotientHom base,d.quotientHom a) ∈ T :=
      hfull.symm ▸ Set.mem_univ _
    obtain ⟨b,hbC,hbD⟩ := hmem
    exact ⟨b,Quotient.exact hbC.symm,Quotient.exact hbD.symm⟩

theorem chosenStableCover_fiber_meets_pc
    {D : Type} [Finite D] {k : ℕ} {w : (Fin k → D) → D}
    (hw : IsSpecialWeakNearUnanimity w)
    (hno : NoProperBinaryAbsorber w) (hnc : NoProperCenter w)
    (c : OperationCongruence w) (hc : IsIrreducibleCongruence c)
    (hnotpc : ¬PolynomiallyComplete c.quotientOperation)
    {B : Set D} (hB : IsPCSubuniverse w B)
    (a base : D) (ha : a∈B) (hpair : (a,base)∈chosenStableCover hc) :
    ∃ b∈B,c.setoid.r base b := by
  classical
  obtain ⟨m,ds,reps,hds,hmem⟩ := hB.exists_congruence_presentation
  let cs : Option (Fin m) → OperationCongruence w := fun j =>
    match j with | none => c | some j => ds j
  let E : Option (Fin m) → Type := fun j => Quotient (cs j).setoid
  let v : ∀ j,(Fin k → E j) → E j := fun j => (cs j).quotientOperation
  letI (j : Option (Fin m)) : Fintype (E j) := Fintype.ofFinite _
  let f : D → ∀ j,E j := fun b j => (cs j).quotientHom b
  let S : Set (∀ j,E j) := Set.range f
  have hS : IsSubuniverse (Relations.productOperation v) S := by
    intro rows hrows
    choose b hb using hrows
    refine ⟨w b,?_⟩
    funext j
    change (cs j).quotientHom (w b)=v j (fun p => rows p j)
    rw [(cs j).quotientHom.map_operation]
    exact congrArg (v j) (funext (fun p => congrFun (hb p) j))
  have hsub : IsSubdirectRelation S := by
    intro j x
    obtain ⟨b,hb⟩ := (cs j).quotientHom_surjective x
    exact ⟨f b,⟨b,rfl⟩,hb⟩
  have hv (j : Option (Fin m)) : IsSpecialWeakNearUnanimity (v j) :=
    (cs j).quotientOperation_isSpecialWeakNearUnanimity hw
  have hnoV (j : Option (Fin m)) : NoProperBinaryAbsorber (v j) :=
    hno.image_of_surjective (cs j).quotientHom (cs j).quotientHom_surjective
  have hncV (j : Option (Fin m)) : NoProperCenter (v j) :=
    hnc.image_of_surjective hw (cs j).quotientHom (cs j).quotientHom_surjective
  have hbinary := pc_subdirect_binary_decomposable_except v hv hnoV hncV
    none (fun j hj => by cases j with
      | none => exact False.elim (hj rfl)
      | some j => exact (hds j).1) hS ⟨f a,a,rfl⟩ hsub
  let target : ∀ j,E j := fun j => match j with
    | none => c.quotientHom base
    | some j => (ds j).quotientHom a
  have htarget : target ∈ S := by
    apply hbinary
    intro i j
    cases i with
    | none =>
      cases j with
      | none => exact ⟨f base,⟨base,rfl⟩,rfl,rfl⟩
      | some j =>
        obtain ⟨b,hbC,hbD⟩ := chosenStableCover_pc_class_lift hw hnc c hc hnotpc (ds j) (hds j) a base hpair
        exact ⟨f b,⟨b,rfl⟩,(Quotient.sound hbC).symm,(Quotient.sound hbD).symm⟩
    | some i =>
      cases j with
      | none =>
        obtain ⟨b,hbC,hbD⟩ := chosenStableCover_pc_class_lift hw hnc c hc hnotpc (ds i) (hds i) a base hpair
        exact ⟨f b,⟨b,rfl⟩,(Quotient.sound hbD).symm,(Quotient.sound hbC).symm⟩
      | some j => exact ⟨f a,⟨a,rfl⟩,rfl,rfl⟩
  obtain ⟨b,hb⟩ := htarget
  refine ⟨b,(hmem b).mpr (fun j => ?_),?_⟩
  · have heq := congrFun hb (some j)
    exact (ds j).setoid.trans ((hmem a).mp ha j) (Quotient.exact heq.symm)
  · exact Quotient.exact (congrFun hb none).symm

end ImpDichotomy.CSP.AlgebraicReductions
