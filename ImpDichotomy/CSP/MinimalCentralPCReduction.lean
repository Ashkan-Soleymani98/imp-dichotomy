import ImpDichotomy.CSP.RefinedCentralPCReduction
import ImpDichotomy.CSP.CoordinateStructuralRefinements

/-!
# Simultaneous minimal central and PC reductions

This proves the central and PC cases of Zhuk Theorem 9.3. Minimize the
actual finite sum of domain cardinalities among supported reductions of
the original structural type. Any smaller nonempty structural subset at
one variable can be patched into a coordinate refinement and propagated
using the proved tree-feasibility theorem, strictly decreasing that sum.
All structural certificates remain in the original final-stage algebras.
-/

namespace ImpDichotomy.CSP.ScopedInstance

open Algebra AlgebraicReductions

variable {X D : Type} [DecidableEq X] {r : ℕ} {w : (Fin r → D) → D}

noncomputable def ClosedDomains.occurringMass (P : ScopedInstance X D) (G : ClosedDomains (X := X) w) : ℕ :=
  ∑ x ∈ P.vars, (G.domains x).card

omit [DecidableEq X] in
theorem ClosedDomains.occurringMass_lt {P : ScopedInstance X D}
    (G H : ClosedDomains (X := X) w) (hsub : G.subset H) (hproper : IsProperReduction P G H) :
    H.occurringMass P < G.occurringMass P := by
  classical
  apply Finset.sum_lt_sum
  · intro x _
    exact Finset.card_le_card (hsub x)
  · obtain ⟨x, hx, hne⟩ := hproper
    exact ⟨x, hx, Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hsub x, hne⟩)⟩

end ImpDichotomy.CSP.ScopedInstance

namespace ImpDichotomy.CSP.ScopedInstance.ReductionStrategy

open Algebra AlgebraicReductions

variable {n : ℕ} {D : Type} [Fintype D] [DecidableEq D]
    {r : ℕ} {w : (Fin r → D) → D} {P : ScopedInstance (Fin n) D}

theorem exists_minimal_central_pc_reduction (S : ReductionStrategy P w)
    (hw : IsSpecialWeakNearUnanimity w) (hr : 2 ≤ r)
    (hconstraints : ∀ c ∈ P.constraints,
      IsSubuniverse (powerOperation w) (c.table : Set (c.scope → D)))
    (hcycle : P.IsCycleConsistent)
    {kind : ReductionKind} (top : ClosedDomains (X := Fin n) w)
    (htop : HasReductionType P kind (S.stages (Fin.last S.length)) top)
    (htopSupported : (P.withDomains top.domains).IsOneConsistent)
    (htopNe : (P.withDomains top.domains).NonemptyDomains)
    (habs : kind ≠ .absorbing) (hlin : kind ≠ .linear) :
    ∃ G : ClosedDomains (X := Fin n) w,
      (∀ x, G.domains x ⊆ top.domains x) ∧
      IsMinimalReductionOfType P kind (S.stages (Fin.last S.length)) G ∧
      (P.withDomains G.domains).IsOneConsistent ∧ (P.withDomains G.domains).NonemptyDomains := by
  classical
  have hinj : Function.Injective (fun G : ClosedDomains (X := Fin n) w => G.domains) := by
    intro G H h
    cases G
    cases H
    cases h
    rfl
  letI : Finite (ClosedDomains (X := Fin n) w) := Finite.of_injective _ hinj
  let A := S.stages (Fin.last S.length)
  let candidates : Set (ClosedDomains (X := Fin n) w) := {G |
    (∀ x, G.domains x ⊆ top.domains x) ∧ HasReductionType P kind A G ∧
      (P.withDomains G.domains).IsOneConsistent ∧ (P.withDomains G.domains).NonemptyDomains}
  have hnonempty : candidates.Nonempty :=
    ⟨top, (fun _ => Finset.Subset.refl _), htop, htopSupported, htopNe⟩
  obtain ⟨G, hG, hmin⟩ := Set.exists_min_image candidates (fun H => H.occurringMass P)
    (Set.toFinite _) hnonempty
  have hGtype : HasReductionType P kind A G := hG.2.1
  have hGs : (P.withDomains G.domains).IsOneConsistent := hG.2.2.1
  have hGne : (P.withDomains G.domains).NonemptyDomains := hG.2.2.2
  have hminimal : ∀ x ∈ P.vars,
      IsMinimalNonemptySubuniverseOf (HasStructuralType kind (A.operation x)) (A.relative G x) := by
    intro x hx
    have htarget : HasStructuralType kind (A.operation x) (A.relative G x) :=
      (hGtype.coordinate_family (fun _ : Unit => x) (fun _ => hx)).coordinate ()
    refine ⟨?_, htarget, ?_⟩
    · obtain ⟨a, ha⟩ := hGne x hx
      exact ⟨⟨a, hGtype.1 x ha⟩, ha⟩
    · intro C hCne hCsub hC
      by_contra hCproper
      obtain ⟨B, hBtype, hBG, hBne, hBfull, hBC⟩ := exists_coordinate_structural_refinement
        hw A G hGtype (S.nonempty (Fin.last S.length)) hGne habs hlin x C hC hCne hCsub
      obtain ⟨H, hHB, hHtype, hHs, hHne⟩ := S.exists_oneConsistent_refined_central_pc_reduction
        hw hr hconstraints hcycle G hGtype.1 hGs B hBtype hBne hBG habs hlin x hBfull
      have hHG : G.subset H := fun y => (hHB y).trans (hBG y)
      have hHproper : IsProperReduction P G H := proper_relative_refinement A G H x hx C hCsub hCproper
        (fun d hd => hBC d (hHB x hd))
      have hHcandidate : H ∈ candidates :=
        ⟨fun y => (hHG y).trans (hG.1 y), hHtype, hHs, hHne⟩
      have hle := hmin H hHcandidate
      have hlt := G.occurringMass_lt H hHG hHproper
      omega
  refine ⟨G, hG.1, ⟨hGtype, ?_⟩, hGs, hGne⟩
  cases kind with
  | absorbing => exact (habs rfl).elim
  | linear => exact (hlin rfl).elim
  | central => exact hminimal
  | pc => exact hminimal

end ImpDichotomy.CSP.ScopedInstance.ReductionStrategy
