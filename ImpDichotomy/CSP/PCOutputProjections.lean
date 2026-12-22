import ImpDichotomy.CSP.PCFormulaProjections
import ImpDichotomy.CSP.PCProductSubuniverses

/-! # Simultaneous output projections of actual finite formulas

The actual occurrence-identification proof of Lemma 8.2 applies to a
whole tuple of displayed outputs. Its only surjectivity requirements are
the literal full original image of this output tuple and full original
images at repeated variables. The target is the actual product algebra;
absence of binary absorbers and centers follows from the coordinate
theorems proved in ProductObstructions.
-/

namespace ImpDichotomy.CSP.Heterogeneous

open Algebra AlgebraicReductions

variable {X J : Type} [Fintype X] [Fintype J]
  {A : X → Type} [∀ x, Fintype (A x)] {m r : ℕ}

def restrictedOutputProjection (C : ∀ x, Set (A x)) (R : Set (∀ x, A x))
    (out : J → X) : Set (∀ j, A (out j)) :=
  {b | ∃ a ∈ R, (∀ x, a x ∈ C x) ∧ ∀ j, a (out j) = b j}

theorem System.nonempty_pc_restricted_output_projection
    (P : System X A m) {w : ∀ x, (Fin r → A x) → A x}
    (hP : P.PreservedBy w) (hw : ∀ x, IsSpecialWeakNearUnanimity (w x))
    (hone : P.IsOneConsistentOn (fun _ => Set.univ))
    (hrepeated : ∀ x, P.RepeatedVariable x → ∀ b : A x, ∃ a ∈ P.Solutions, a x = b)
    (C : ∀ x, Set (A x)) (hC : ∀ x, IsPCSubuniverse (w x) (C x))
    (out : J → X)
    (hfull : ∀ b : ∀ j, A (out j), ∃ a ∈ P.Solutions, ∀ j, a (out j) = b j)
    (hno : ∀ j, NoProperBinaryAbsorber (w (out j)))
    (hnc : ∀ j, NoProperCenter (w (out j)))
    (hne : (restrictedOutputProjection C P.Solutions out).Nonempty) :
    IsPCSubuniverse (Relations.productOperation (fun j => w (out j)))
      (restrictedOutputProjection C P.Solutions out) := by
  classical
  obtain ⟨b₀,a₀,ha₀,ha₀C,_⟩ := hne
  let W := P.independentOperation hP
  have hW := P.independentOperation_special hP hw
  let C₀ : Set P.IndependentCarrier := {a | ∀ x, P.independentValueHom hP x a ∈ C x}
  have hC₀ : IsPCSubuniverse W C₀ := pc_hom_family_preimage hW w
    (P.independentValueHom hP) (P.independentValueHom_surjective hP hone ha₀) C hC
  have hident : ∀ i : P.MergeOccurrence, ∀ b : A i.val.var,
      ∃ a : P.IndependentCarrier,
        (∀ j : P.MergeOccurrence, P.mergeLeftHom hP j a = P.mergeRightHom hP j a) ∧
        P.mergeLeftHom hP i a = b := by
    intro i b
    obtain ⟨a,ha,hai⟩ := hrepeated i.val.var (P.mergeOccurrence_repeated i) b
    exact ⟨P.independentSolutionTuple ha,
      fun j => P.independentSolutionTuple_identified hP ha j (Finset.mem_univ _),hai⟩
  have hCeq : IsPCSubuniverse (restrictedOperation (P.identifiedTuples_closed hP))
      {a : P.identifiedTuples hP | a.val ∈ C₀} :=
    hC₀.restrict_to_finite_identifications hW (fun i => hw i.val.var)
      (P.mergeLeftHom hP) (P.mergeRightHom hP) hident Finset.univ
  let q : OperationHom (restrictedOperation (P.identifiedTuples_closed hP))
      (Relations.productOperation (fun j => w (out j))) := {
    toFun := fun a j => P.independentValueHom hP (out j) a.val
    map_operation := fun args => funext (fun j =>
      (P.independentValueHom hP (out j)).map_operation (fun i => (args i).val))
  }
  have hq : Function.Surjective q := by
    intro b
    obtain ⟨a,ha,hab⟩ := hfull b
    refine ⟨⟨P.independentSolutionTuple ha,P.independentSolutionTuple_identified hP ha⟩,?_⟩
    funext j
    exact (P.independentValueHom_solution hP ha (out j)).trans (hab j)
  have htargetNe : ({a : P.identifiedTuples hP | a.val ∈ C₀} : Set (P.identifiedTuples hP)).Nonempty := by
    refine ⟨⟨P.independentSolutionTuple ha₀,P.independentSolutionTuple_identified hP ha₀⟩,?_⟩
    intro x
    change P.independentValueHom hP x (P.independentSolutionTuple ha₀) ∈ C x
    rw [P.independentValueHom_solution hP ha₀]
    exact ha₀C x
  have hImage := hCeq.image_of_surjective_into_noObstructions q hq
    (restrictedOperation_isSpecialWeakNearUnanimity (P.identifiedTuples_closed hP) hW)
    (product_noProperBinaryAbsorber _ (fun j => (hw (out j)).1.1) hno)
    (product_noProperCenter _ (fun j => hw (out j)) hnc) htargetNe
  have heq : q '' {a : P.identifiedTuples hP | a.val ∈ C₀} =
      restrictedOutputProjection C P.Solutions out := by
    ext b
    constructor
    · rintro ⟨a,ha,hab⟩
      exact ⟨fun x => P.independentValueHom hP x a.val,
        P.identifiedTuple_solution hP a,ha,fun j => congrFun hab j⟩
    · rintro ⟨a,ha,haC,hab⟩
      refine ⟨⟨P.independentSolutionTuple ha,P.independentSolutionTuple_identified hP ha⟩,?_,?_⟩
      · intro x
        change P.independentValueHom hP x (P.independentSolutionTuple ha) ∈ C x
        rw [P.independentValueHom_solution hP ha]
        exact haC x
      · funext j
        exact (P.independentValueHom_solution hP ha (out j)).trans (hab j)
  exact heq ▸ hImage

end ImpDichotomy.CSP.Heterogeneous
