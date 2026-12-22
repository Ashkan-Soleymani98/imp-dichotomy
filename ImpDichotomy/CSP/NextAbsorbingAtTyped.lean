import ImpDichotomy.CSP.NextCentralPCAt
import ImpDichotomy.CSP.MinimalAbsorbingAdapter

/-! # The proper absorbing next reduction in actual current-domain algebras -/

namespace ImpDichotomy.CSP.ScopedInstance.ReductionStrategy

open Algebra AlgebraicReductions

variable {X D : Type} [DecidableEq X] [Fintype D] {r : ℕ}
    {w : (Fin r → D) → D} {P : ScopedInstance X D}

theorem exists_next_absorbing_at (S : ReductionStrategy P w)
    (hconstraints : ∀ c ∈ P.constraints,
      IsSubuniverse (powerOperation w) (c.table : Set (c.scope → D)))
    (x : X) (hx : x ∈ P.vars)
    (C : Set ((S.stages (Fin.last S.length)).domains x : Set D))
    (hC : BinaryAbsorbs ((S.stages (Fin.last S.length)).operation x) Set.univ C)
    (hCne : C.Nonempty) (hCproper : C ≠ Set.univ) :
    ∃ G : ClosedDomains (X := X) w,
      IsMinimalReductionOfType P .absorbing (S.stages (Fin.last S.length)) G ∧
      (P.withDomains G.domains).IsOneConsistent ∧ (P.withDomains G.domains).NonemptyDomains ∧
      IsProperReduction P (S.stages (Fin.last S.length)) G ∧
      ∀ d ∈ G.domains x, ∃ a ∈ C, a.val = d := by
  classical
  let A := S.stages (Fin.last S.length)
  let Cfin := A.coordinateImage x C
  let f := restrictedInclusionHom (A.closed x)
  have hambient : f '' Set.univ = (A.domains x : Set D) := by
    ext d
    constructor
    · rintro ⟨a, _, rfl⟩
      exact a.property
    · intro hd
      exact ⟨⟨d, hd⟩, Set.mem_univ _, rfl⟩
  have himage : f '' C = (Cfin : Set D) := by
    ext d
    change (∃ a ∈ C, a.val = d) ↔ d ∈ A.coordinateImage x C
    exact (A.mem_coordinateImage x C d).symm
  have hrawC : BinaryAbsorbs w (A.domains x : Set D) (Cfin : Set D) := by
    have h := hC.image f
    rw [hambient, himage] at h
    exact h
  have hCfinNe : Cfin.Nonempty := by
    obtain ⟨a, ha⟩ := hCne
    exact ⟨a.val, (A.mem_coordinateImage x C a.val).mpr ⟨a, ha, rfl⟩⟩
  obtain ⟨term, raw, hrawCsub, hrawA, hs, hne, hclosed, hterm, hminimal⟩ :=
    P.exists_minimal_absorbing_reduction_at A.domains (S.oneConsistent (Fin.last S.length))
      A.closed (S.nonempty (Fin.last S.length)) hconstraints x Cfin hCfinNe hrawC
  let G : ClosedDomains (X := X) w := ⟨raw, hclosed⟩
  have htype : HasReductionType P .absorbing A G := ⟨hrawA, term, fun y _ => hterm y⟩
  have hmin : IsMinimalReductionOfType P .absorbing A G := ⟨htype, term, hminimal⟩
  have hselected : ∀ d ∈ G.domains x, ∃ a ∈ C, a.val = d :=
    fun d hd => (A.mem_coordinateImage x C d).mp (hrawCsub hd)
  exact ⟨G, hmin, hs, hne, proper_reduction_of_coordinate_image_subset A G x hx C hCproper hselected,
    hselected⟩

end ImpDichotomy.CSP.ScopedInstance.ReductionStrategy
