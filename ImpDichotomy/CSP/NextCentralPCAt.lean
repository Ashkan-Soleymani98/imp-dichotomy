import ImpDichotomy.CSP.NextCentralPCReduction
import ImpDichotomy.CSP.SingleCoordinateRestrictions

/-!
# Proper central and PC next reductions at a selected variable

These are the two remaining branches of Zhuk Theorem 9.2. The output is
one-consistent, nonempty at every actual variable, of the original
structural type, and proper at the selected variable. Its selected domain
is contained in the actual requested center or PC subuniverse.
-/

namespace ImpDichotomy.CSP.ScopedInstance

open Algebra AlgebraicReductions

variable {X D : Type} {r : ℕ} {w : (Fin r → D) → D}

theorem proper_reduction_of_coordinate_image_subset {P : ScopedInstance X D}
    (A G : ClosedDomains (X := X) w) (x : X) (hx : x ∈ P.vars)
    (C : Set (A.domains x : Set D)) (hC : C ≠ Set.univ)
    (hG : ∀ d ∈ G.domains x, ∃ a ∈ C, a.val = d) : IsProperReduction P A G := by
  refine ⟨x, hx, ?_⟩
  intro heq
  obtain ⟨a, ha⟩ := (Set.ne_univ_iff_exists_notMem C).mp hC
  have haG : a.val ∈ G.domains x := heq.symm ▸ a.property
  obtain ⟨b, hb, hba⟩ := hG a.val haG
  exact ha ((Subtype.ext hba : b = a) ▸ hb)

theorem coordinate_restriction_other_domain [Fintype D]
    (A : ClosedDomains (X := X) w) (x y : X) (C : Set (A.domains x : Set D))
    (hC : IsSubuniverse (A.operation x) C) (hy : y ≠ x) :
    (A.restrictCoordinate x C hC).domains y = A.domains y := by
  apply Finset.Subset.antisymm (A.restrictCoordinate_subset x C hC y)
  intro d hd
  have hrel := A.relative_restrictCoordinate_other x y C hC hy
  have hmem : (⟨d, hd⟩ : (A.domains y : Set D)) ∈
      A.relative (A.restrictCoordinate x C hC) y := hrel.symm ▸ Set.mem_univ _
  exact hmem

end ImpDichotomy.CSP.ScopedInstance

namespace ImpDichotomy.CSP.ScopedInstance.ReductionStrategy

open Algebra AlgebraicReductions

variable {n : ℕ} {D : Type} [Fintype D] [DecidableEq D]
    {r : ℕ} {w : (Fin r → D) → D} {P : ScopedInstance (Fin n) D}

theorem exists_next_central_at (S : ReductionStrategy P w)
    (hw : IsSpecialWeakNearUnanimity w) (hr : 2 ≤ r)
    (hconstraints : ∀ c ∈ P.constraints,
      IsSubuniverse (powerOperation w) (c.table : Set (c.scope → D)))
    (hcycle : P.IsCycleConsistent) (x : Fin n) (hx : x ∈ P.vars)
    (C : Set ((S.stages (Fin.last S.length)).domains x : Set D))
    (hC : IsCenter ((S.stages (Fin.last S.length)).operation x) C)
    (hCne : C.Nonempty) (hCproper : C ≠ Set.univ) :
    ∃ G : ClosedDomains (X := Fin n) w,
      HasReductionType P .central (S.stages (Fin.last S.length)) G ∧
      (P.withDomains G.domains).IsOneConsistent ∧ (P.withDomains G.domains).NonemptyDomains ∧
      IsProperReduction P (S.stages (Fin.last S.length)) G ∧
      ∀ d ∈ G.domains x, ∃ a ∈ C, a.val = d := by
  classical
  let A := S.stages (Fin.last S.length)
  let B := A.restrictCoordinate x C hC.closed
  have hAne : ∀ y ∈ P.vars, (A.domains y).Nonempty := S.nonempty (Fin.last S.length)
  have hB : HasReductionType P .central A B := A.restrictCoordinate_central hw hAne x C hC
  have hBne : ∀ y ∈ P.vars, (B.domains y).Nonempty :=
    A.restrictCoordinate_nonempty hAne x C hC.closed hCne
  have hfull : ∀ y, y ≠ x → B.domains y = A.domains y := by
    intro y hy
    exact coordinate_restriction_other_domain A x y C hC.closed hy
  obtain ⟨G, hGB, htype, hs, hne⟩ := S.exists_oneConsistent_central_pc_reduction hw hr hconstraints
    hcycle B hB hBne (by decide : ReductionKind.central ≠ .absorbing)
    (by decide : ReductionKind.central ≠ .linear) x hfull
  have hGC : ∀ d ∈ G.domains x, ∃ a ∈ C, a.val = d :=
    fun d hd => (A.mem_restrictCoordinate_self x C hC.closed d).mp (hGB x hd)
  exact ⟨G, htype, hs, hne, proper_reduction_of_coordinate_image_subset A G x hx C hCproper hGC, hGC⟩

theorem exists_next_pc_at (S : ReductionStrategy P w)
    (hw : IsSpecialWeakNearUnanimity w) (hr : 2 ≤ r)
    (hconstraints : ∀ c ∈ P.constraints,
      IsSubuniverse (powerOperation w) (c.table : Set (c.scope → D)))
    (hcycle : P.IsCycleConsistent)
    (hno : ∀ y ∈ P.vars,
      NoProperBinaryAbsorber ((S.stages (Fin.last S.length)).operation y) ∧
        NoProperCenter ((S.stages (Fin.last S.length)).operation y))
    (x : Fin n) (hx : x ∈ P.vars)
    (C : Set ((S.stages (Fin.last S.length)).domains x : Set D))
    (hC : IsPCSubuniverse ((S.stages (Fin.last S.length)).operation x) C)
    (hCne : C.Nonempty) (hCproper : C ≠ Set.univ) :
    ∃ G : ClosedDomains (X := Fin n) w,
      HasReductionType P .pc (S.stages (Fin.last S.length)) G ∧
      (P.withDomains G.domains).IsOneConsistent ∧ (P.withDomains G.domains).NonemptyDomains ∧
      IsProperReduction P (S.stages (Fin.last S.length)) G ∧
      ∀ d ∈ G.domains x, ∃ a ∈ C, a.val = d := by
  classical
  let A := S.stages (Fin.last S.length)
  let hclosed := hC.closed (restrictedOperation_idempotent (A.closed x) hw.1.1)
  let B := A.restrictCoordinate x C hclosed
  have hAne : ∀ y ∈ P.vars, (A.domains y).Nonempty := S.nonempty (Fin.last S.length)
  have hB : HasReductionType P .pc A B := A.restrictCoordinate_pc hw hno x C hC
  have hBne : ∀ y ∈ P.vars, (B.domains y).Nonempty :=
    A.restrictCoordinate_nonempty hAne x C hclosed hCne
  have hfull : ∀ y, y ≠ x → B.domains y = A.domains y := by
    intro y hy
    exact coordinate_restriction_other_domain A x y C hclosed hy
  obtain ⟨G, hGB, htype, hs, hne⟩ := S.exists_oneConsistent_central_pc_reduction hw hr hconstraints
    hcycle B hB hBne (by decide : ReductionKind.pc ≠ .absorbing)
    (by decide : ReductionKind.pc ≠ .linear) x hfull
  have hGC : ∀ d ∈ G.domains x, ∃ a ∈ C, a.val = d :=
    fun d hd => (A.mem_restrictCoordinate_self x C hclosed d).mp (hGB x hd)
  exact ⟨G, htype, hs, hne, proper_reduction_of_coordinate_image_subset A G x hx C hCproper hGC, hGC⟩

end ImpDichotomy.CSP.ScopedInstance.ReductionStrategy
