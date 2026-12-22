import ImpDichotomy.CSP.StructuralChainRestrictions

/-!
# The nonlinear-guard branch of Zhuk 8.27

Transport the two terminal linear restrictions and the nonlinear guard
into the actual common predecessor algebra. The two linear restrictions
have a common point, so their intersection is a genuine nonempty linear
subuniverse. The checked different-types intersection theorem then meets
the nonempty nonlinear guard. This is the precise finite intersection
step used in the three-corner relation construction.
-/

namespace ImpDichotomy.CSP.AlgebraicReductions

open Algebra ScopedInstance

variable {D : Type} [Fintype D] {r s t : ℕ} {w : (Fin r → D) → D}

theorem structural_grid_linear_terminal_nonlinear_guard
    (hw : IsSpecialWeakNearUnanimity w) (hr : 2 ≤ r)
    (A : StructuralChain w (s + 1)) (B : StructuralChain w (t + 1))
    (hA : A.kinds (Fin.last s) = .linear) (hB : B.kinds (Fin.last t) = .linear)
    {kind : ReductionKind} {C : Set D} (hC : HasStructuralType kind w C)
    (hkind : kind ≠ .linear)
    (hcorner : (A.stages (Fin.last (s + 1)) ∩ B.stages (Fin.last (t + 1))).Nonempty)
    (hne : (C ∩ (A.stages (Fin.last s).castSucc ∩ B.stages (Fin.last t).castSucc)).Nonempty) :
    (C ∩ (A.stages (Fin.last (s + 1)) ∩ B.stages (Fin.last (t + 1)))).Nonempty := by
  classical
  let i := Fin.last s
  let j := Fin.last t
  let H := A.stages i.castSucc ∩ B.stages j.castSucc
  let hH := (A.closed i.castSucc).inter (B.closed j.castSucc)
  let v := restrictedOperation hH
  letI : Fintype H := Fintype.ofFinite _
  have hv : IsSpecialWeakNearUnanimity v := restrictedOperation_isSpecialWeakNearUnanimity hH hw
  have hAnext : (A.stages i.succ ∩ B.stages j.castSucc).Nonempty := by
    obtain ⟨d, hdA, hdB⟩ := hcorner
    exact ⟨d, hdA, B.subset j hdB⟩
  have hBnext : (B.stages j.succ ∩ A.stages i.castSucc).Nonempty := by
    obtain ⟨d, hdA, hdB⟩ := hcorner
    exact ⟨d, hdB, A.subset i hdA⟩
  have hlinA : IsLinearSubuniverse v {d : H | d.val ∈ A.stages i.succ} := by
    have h := structural_chain_step_restrict_of_nonempty hw hr A B i j.castSucc hAnext
    have hA' : A.kinds i = .linear := hA
    simpa only [hA', HasStructuralType] using h
  have hlinB : IsLinearSubuniverse v {d : H | d.val ∈ B.stages j.succ} := by
    have h := structural_chain_step_restrict_of_nonempty hw hr B A j i.castSucc hBnext
    have h' := h.change_ambient (Set.inter_comm _ _) hH
    have hB' : B.kinds j = .linear := hB
    simpa only [hB', HasStructuralType] using h'
  have hfull : (A.stages i.castSucc ∩ B.stages (Fin.last (t + 1))).Nonempty := by
    obtain ⟨d, hdA, hdB⟩ := hcorner
    exact ⟨d, A.subset i hdA, hdB⟩
  have hC' : HasStructuralType kind v {d : H | d.val ∈ C} :=
    A.transport_grid_of_nonempty B hw hr hC i.castSucc j.castSucc hfull hne
  have hCne : ({d : H | d.val ∈ C} : Set H).Nonempty := by
    obtain ⟨d, hdC, hdA, hdB⟩ := hne
    exact ⟨⟨d, hdA, hdB⟩, hdC⟩
  have hLne : ({d : H | d.val ∈ A.stages i.succ} ∩
      {d : H | d.val ∈ B.stages j.succ}).Nonempty := by
    obtain ⟨d, hdA, hdB⟩ := hcorner
    exact ⟨⟨d, A.subset i hdA, B.subset j hdB⟩, hdA, hdB⟩
  obtain ⟨d, hdC, hdA, hdB⟩ := structural_different_types_intersect hv hr hC' hCne
    (kindB := .linear) (hlinA.inter hlinB) hLne hkind
  exact ⟨d.val, hdC, hdA, hdB⟩

end ImpDichotomy.CSP.AlgebraicReductions
