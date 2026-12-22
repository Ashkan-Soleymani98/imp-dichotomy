import ImpDichotomy.Reduction.Core
import ImpDichotomy.Reduction.NumberedPinRemoval

/-! # Genuine CSP pin removal for finite relational cores

Every canonical endomorphism has a relation-preserving inverse. Thus the
canonical substitution gadget preserves satisfiability independently of
any polynomial query. Conflicting pin lists still require rejection by
the actual binary reduction.
-/

namespace ImpDichotomy.Reduction

variable {D X : Type} [Fintype D] {Γ : Language D}

theorem IsCore.exists_inverse (hcore : IsCore Γ) (h : endomorphisms Γ) :
    ∃ t : endomorphisms Γ, ∀ a, t.val (h.val a) = a := by
  classical
  let e := Equiv.ofBijective h.val ⟨hcore h, Finite.surjective_of_injective (hcore h)⟩
  refine ⟨⟨(e.symm : D → D), inverse_preserves_of_equiv Γ e h.property⟩, ?_⟩
  intro a
  exact e.symm_apply_apply a

theorem IsCore.pinRemoval_satisfiable_iff (hcore : IsCore Γ)
    (P : Instance Γ X) (pins : X → Option D) :
    (pinRemovalInstance P pins).Solutions.Nonempty ↔ PinnedSatisfiable P pins := by
  constructor
  · rintro ⟨assignment, h⟩
    obtain ⟨hsource, hcanonical⟩ := (mem_solutions_pinRemovalInstance P pins assignment).mp h
    let h : endomorphisms Γ := ⟨assignment ∘ Sum.inr, hcanonical⟩
    obtain ⟨t, ht⟩ := hcore.exists_inverse h
    refine ⟨t.val ∘ (assignment ∘ pinVariable pins), endomorphism_maps_solution t P hsource, ?_⟩
    intro x b hb
    change t.val (assignment (pinVariable pins x)) = b
    rw [pinVariable, hb]
    exact ht b
  · rintro ⟨source, hsource, hpins⟩
    let assignment : X ⊕ D → D := Sum.elim source id
    refine ⟨assignment, (mem_solutions_pinRemovalInstance P pins assignment).mpr ⟨?_, ?_⟩⟩
    · have heq : assignment ∘ pinVariable pins = source := by
        funext x
        cases hx : pins x with
        | none => simp only [Function.comp_def, pinVariable, hx, assignment, Sum.elim_inl]
        | some b =>
            simpa only [Function.comp_def, pinVariable, hx, assignment, Sum.elim_inr, id_eq] using
              (hpins x b hx).symm
      rw [heq]
      exact hsource
    · exact (1 : endomorphisms Γ).property

theorem IsCore.numberedPinRemoval_satisfiable_iff [DecidableEq D] {k s d : ℕ}
    (hcore : IsCore Γ) (enumeration : D ≃ Fin k) (q : Complexity.Input Γ s)
    (pins : List (Fin q.declarations.length × D)) (hc : PinListConsistent pins)
    (G : Complexity.SparsePolynomial D d) :
    (NumberedPinRemoval.input enumeration q pins G).instance.Solutions.Nonempty ↔ PinListSatisfiable q.instance pins := by
  have hrename : (NumberedPinRemoval.input enumeration q pins G).instance.Solutions.Nonempty ↔
      (pinRemovalInstance q.instance (pinMapOfList pins)).Solutions.Nonempty := by
    constructor
    · rintro ⟨assignment, h⟩
      exact ⟨assignment ∘ NumberedPinRemoval.variableEquiv enumeration q,
        (NumberedPinRemoval.solution_iff enumeration q pins G assignment).mp h⟩
    · rintro ⟨assignment, h⟩
      let e := NumberedPinRemoval.variableEquiv enumeration q
      refine ⟨assignment ∘ e.symm, (NumberedPinRemoval.solution_iff enumeration q pins G _).mpr ?_⟩
      have heq : (assignment ∘ e.symm) ∘ e = assignment := by
        funext x
        exact congrArg assignment (e.symm_apply_apply x)
      rw [heq]
      exact h
  rw [hrename, hcore.pinRemoval_satisfiable_iff]
  exact (pinListSatisfiable_iff_pinMap q.instance pins hc).symm

end ImpDichotomy.Reduction
