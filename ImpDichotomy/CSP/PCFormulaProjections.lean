import ImpDichotomy.CSP.OccurrenceIdentifications
import ImpDichotomy.CSP.PCImages
import ImpDichotomy.CSP.HomStructuralFamilies

/-! # Zhuk Lemma 8.2 on actual finite native formulas

The independent-constraint carrier, all occurrence identifications, and
the original solution projection are literal constructions. Full images
are needed only for genuinely repeated original variables and the
displayed output. No full subdirect solution relation is assumed.
Nonemptiness of the reduced projection is explicit.
-/

namespace ImpDichotomy.CSP.Heterogeneous

open Algebra AlgebraicReductions

variable {X : Type} [Fintype X] {A : X → Type} [∀ x, Fintype (A x)] {m r : ℕ}

theorem System.nonempty_pc_restricted_projection
    (P : System X A m) {w : ∀ x, (Fin r → A x) → A x}
    (hP : P.PreservedBy w) (hw : ∀ x, IsSpecialWeakNearUnanimity (w x))
    (hone : P.IsOneConsistentOn (fun _ => Set.univ))
    (hrepeated : ∀ x, P.RepeatedVariable x → ∀ b : A x, ∃ a ∈ P.Solutions, a x = b)
    (C : ∀ x, Set (A x)) (hC : ∀ x, IsPCSubuniverse (w x) (C x))
    (root : X) (hroot : ∀ b : A root, ∃ a ∈ P.Solutions, a root = b)
    (hno : NoProperBinaryAbsorber (w root)) (hnc : NoProperCenter (w root))
    (hne : (restrictedCoordinateProjection C P.Solutions root).Nonempty) :
    IsPCSubuniverse (w root) (restrictedCoordinateProjection C P.Solutions root) := by
  classical
  obtain ⟨b₀,a₀,ha₀,ha₀C,ha₀root⟩ := hne
  let W := P.independentOperation hP
  have hW := P.independentOperation_special hP hw
  let C₀ : Set P.IndependentCarrier := {a | ∀ x, P.independentValueHom hP x a ∈ C x}
  have hC₀ : IsPCSubuniverse W C₀ := pc_hom_family_preimage hW w
    (P.independentValueHom hP) (P.independentValueHom_surjective hP hone ha₀) C hC
  have hfull : ∀ i : P.MergeOccurrence, ∀ b : A i.val.var,
      ∃ a : P.IndependentCarrier,
        (∀ j : P.MergeOccurrence, P.mergeLeftHom hP j a = P.mergeRightHom hP j a) ∧
        P.mergeLeftHom hP i a = b := by
    intro i b
    obtain ⟨a,ha,hai⟩ := hrepeated i.val.var (P.mergeOccurrence_repeated i) b
    refine ⟨P.independentSolutionTuple ha,?_,hai⟩
    intro j
    exact P.independentSolutionTuple_identified hP ha j (Finset.mem_univ _)
  have hCeq : IsPCSubuniverse (restrictedOperation (P.identifiedTuples_closed hP))
      {a : P.identifiedTuples hP | a.val ∈ C₀} :=
    hC₀.restrict_to_finite_identifications hW (fun i => hw i.val.var)
      (P.mergeLeftHom hP) (P.mergeRightHom hP) hfull Finset.univ
  let q := (P.independentValueHom hP root).comp (restrictedInclusionHom (P.identifiedTuples_closed hP))
  have hq : Function.Surjective q := by
    intro b
    obtain ⟨a,ha,haroot⟩ := hroot b
    exact ⟨⟨P.independentSolutionTuple ha,P.independentSolutionTuple_identified hP ha⟩,
      (P.independentValueHom_solution hP ha root).trans haroot⟩
  have htargetNe : ({a : P.identifiedTuples hP | a.val ∈ C₀} : Set (P.identifiedTuples hP)).Nonempty := by
    refine ⟨⟨P.independentSolutionTuple ha₀,P.independentSolutionTuple_identified hP ha₀⟩,?_⟩
    intro x
    change P.independentValueHom hP x (P.independentSolutionTuple ha₀) ∈ C x
    rw [P.independentValueHom_solution hP ha₀]
    exact ha₀C x
  have hImage := hCeq.image_of_surjective_into_noObstructions q hq
    (restrictedOperation_isSpecialWeakNearUnanimity (P.identifiedTuples_closed hP) hW)
    hno hnc htargetNe
  have heq : q '' {a : P.identifiedTuples hP | a.val ∈ C₀} =
      restrictedCoordinateProjection C P.Solutions root := by
    ext b
    constructor
    · rintro ⟨a,ha,hab⟩
      exact ⟨fun x => P.independentValueHom hP x a.val,
        P.identifiedTuple_solution hP a,ha,hab⟩
    · rintro ⟨a,ha,haC,haroot⟩
      refine ⟨⟨P.independentSolutionTuple ha,P.independentSolutionTuple_identified hP ha⟩,?_,?_⟩
      · intro x
        change P.independentValueHom hP x (P.independentSolutionTuple ha) ∈ C x
        rw [P.independentValueHom_solution hP ha]
        exact haC x
      · exact (P.independentValueHom_solution hP ha root).trans haroot
  exact heq ▸ hImage

end ImpDichotomy.CSP.Heterogeneous
