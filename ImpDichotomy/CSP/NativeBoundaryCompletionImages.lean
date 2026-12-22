import ImpDichotomy.CSP.NativeCurrentRelations
import ImpDichotomy.CSP.LinearBoundaryCompletion

/-! # Literal finite boundary-completion domains and their native images -/

namespace ImpDichotomy.CSP.Heterogeneous

open Algebra AlgebraicReductions ScopedInstance

variable {X D : Type} [Fintype X] [DecidableEq X] [Fintype D] [DecidableEq D]
    {r m : ℕ} {w : (Fin r → D) → D} {A : X → Finset D}

variable (U : System X (fun x => (A x : Set D)) m)
    (E G : ClosedDomains (X := X) w) (hEA : ∀ x,E.domains x⊆A x)
    (hGE : E.subset G) (free : Finset X)
    (hF : ∀ x,IsSubuniverse (E.operation x)
      (boundaryCompletion (U.currentRelation E hEA) free (E.relative G) x))

include hGE in
theorem native_boundaryCompletion_free (x : X) (hx : x∈free) :
    (E.ofRelativeFamily (boundaryCompletion (U.currentRelation E hEA) free (E.relative G)) hF).domains x=
      G.domains x := by
  let B := E.ofRelativeFamily (boundaryCompletion (U.currentRelation E hEA) free (E.relative G)) hF
  have hrel : E.relative B x=E.relative G x := by
    rw [E.relative_ofRelativeFamily,boundaryCompletion_of_mem _ _ _ hx]
  apply Finset.ext
  intro a
  constructor
  · intro ha
    let aE : (E.domains x : Set D) := ⟨a,E.ofRelativeFamily_subset _ hF x ha⟩
    have hm : aE∈E.relative B x := ha
    exact (Set.ext_iff.mp hrel aE).mp hm
  · intro ha
    let aE : (E.domains x : Set D) := ⟨a,hGE x ha⟩
    have hm : aE∈E.relative G x := ha
    exact (Set.ext_iff.mp hrel aE).mpr hm

include hGE in
theorem native_boundaryCompletion_internal_image (x : X) (hx : x∉free) :
    {a : (A x : Set D) | a.val∈
      (E.ofRelativeFamily (boundaryCompletion (U.currentRelation E hEA) free (E.relative G)) hF).domains x}=
    restrictedCoordinateImage U.Solutions
      (fun q => {a : (A q : Set D) | a.val∈if q∈free then G.domains q else E.domains q}) x := by
  let F := boundaryCompletion (U.currentRelation E hEA) free (E.relative G)
  let B := E.ofRelativeFamily F hF
  have hrel (q : X) : E.relative B q=F q := E.relative_ofRelativeFamily F hF q
  apply Set.ext
  intro a
  constructor
  · intro ha
    let aE : (E.domains x : Set D) := ⟨a.val,E.ofRelativeFamily_subset F hF x ha⟩
    have haF : aE∈F x := (Set.ext_iff.mp (hrel x) aE).mp ha
    dsimp only [F] at haF
    rw [boundaryCompletion_of_not_mem _ _ _ hx] at haF
    obtain ⟨row,hrow,hrowC,hrowx⟩ := haF
    let original := U.currentInclusion E hEA row
    refine ⟨original,hrow,?_,?_⟩
    · intro q
      change (row q).val∈if q∈free then G.domains q else E.domains q
      by_cases hq : q∈free
      · have hqC := (boundaryRestriction_mem_iff free (E.relative G) row).mp hrowC q hq
        simpa only [if_pos hq] using hqC
      · simpa only [if_neg hq] using (row q).property
    · have hval : (row x).val=a.val := congrArg Subtype.val hrowx
      exact Subtype.ext hval
  · rintro ⟨row,hrow,hrowC,hrowx⟩
    have hrowE : ∀ q,(row q).val∈E.domains q := by
      intro q
      by_cases hq : q∈free
      · exact hGE q (by simpa only [if_pos hq] using hrowC q)
      · simpa only [if_neg hq] using hrowC q
    have hxval : (row x).val=a.val := congrArg Subtype.val hrowx
    let aE : (E.domains x : Set D) := ⟨a.val,hxval ▸ hrowE x⟩
    let current : ∀ q,(E.domains q : Set D) := fun q => ⟨(row q).val,hrowE q⟩
    have hcurrent : current∈U.currentRelation E hEA :=
      U.currentRelation_of_native_row E hEA row hrow hrowE
    have hcurrentC : ∀ q,current q∈boundaryRestriction free (E.relative G) q := by
      apply (boundaryRestriction_mem_iff free (E.relative G) current).mpr
      intro q hq
      simpa only [if_pos hq] using hrowC q
    have haF : aE∈F x := by
      dsimp only [F]
      rw [boundaryCompletion_of_not_mem _ _ _ hx]
      exact ⟨current,hcurrent,hcurrentC,Subtype.ext hxval⟩
    exact (Set.ext_iff.mp (hrel x) aE).mpr haF

end ImpDichotomy.CSP.Heterogeneous
