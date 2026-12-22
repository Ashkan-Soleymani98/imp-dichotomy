import ImpDichotomy.Complexity.MachinePinRemoval
import ImpDichotomy.Reduction.NumberedPinRemoval

/-!
# Exact external-byte correctness of machine pin removal

The actual raw transformation produces precisely the canonical encoding of
the numbered typed semantic gadget. This connects the machine execution bound
to the previously proved recovery argument and keeps the original degree.
-/

namespace ImpDichotomy

@[simp] theorem Constraint.renameVariables_rename {D X Y Z : Type} {Γ : Language D}
    (c : Constraint Γ X) (f : X → Y) (g : Y → Z) :
    (c.renameVariables f).renameVariables g = c.renameVariables (g ∘ f) := rfl

end ImpDichotomy

namespace ImpDichotomy.Complexity.PinRemovalMachine

open Reduction

variable {D : Type} [Fintype D] [DecidableEq D] {Γ : Language D} {s d k : ℕ}

@[simp] theorem variableEquiv_val (enumeration : D ≃ Fin k) (q : Input Γ s)
    (x : Fin q.declarations.length ⊕ D) :
    (NumberedPinRemoval.variableEquiv enumeration q x).val =
      (PinSubstitutionMachine.variableEquiv enumeration q.declarations.length x).val := rfl

@[simp] theorem variableEquiv_inr_val (enumeration : D ≃ Fin k) (q : Input Γ s) (a : D) :
    (NumberedPinRemoval.variableEquiv enumeration q (Sum.inr a)).val =
      q.declarations.length + (enumeration a).val := rfl

theorem erase_translatedConstraint (enumeration : D ≃ Fin k) (q : Input Γ s)
    (pins : List (Fin q.declarations.length × D)) (c : Constraint Γ (Fin q.declarations.length)) :
    BinaryInput.Unbounded.eraseConstraint (c.renameVariables
      (NumberedPinRemoval.variableEquiv enumeration q ∘ pinVariable (pinMapOfList pins))) =
      PinSubstitutionMachine.constraint enumeration (BinaryInput.Unbounded.eraseConstraint c,
        (q.declarations.length, pins.map (fun pin => (pin.1.val, pin.2)))) := by
  simp only [BinaryInput.Unbounded.eraseConstraint, Constraint.renameVariables,
    PinSubstitutionMachine.constraint, PinSubstitutionMachine.scope, List.map_ofFn]
  refine Prod.ext rfl ?_
  apply congrArg List.ofFn
  funext i
  exact (variableEquiv_val enumeration q _).trans
    (PinSubstitutionMachine.replacement_typed enumeration pins (c.scope i)).symm

theorem erase_canonicalConstraint (enumeration : D ≃ Fin k) (q : Input Γ s) (c : Constraint Γ D) :
    BinaryInput.Unbounded.eraseConstraint (c.renameVariables
      (NumberedPinRemoval.variableEquiv enumeration q ∘ Sum.inr)) =
      IndexShiftMachine.constraint (domainConstraint enumeration c, q.declarations.length) := by
  simp [BinaryInput.Unbounded.eraseConstraint, Constraint.renameVariables, IndexShiftMachine.constraint,
    domainConstraint, IndexShiftMachine.indices, List.map_ofFn, Function.comp_def,
    PinSubstitutionMachine.variableEquiv]

theorem erase_queryTerm (enumeration : D ≃ Fin k) (q : Input Γ s) (t : Term D d) :
    BinaryInput.Unbounded.eraseTerm (t.renameVariables
      (NumberedPinRemoval.variableEquiv enumeration q ∘ Sum.inr)) =
      IndexShiftMachine.term (domainTerm enumeration t, q.declarations.length) := by
  simp [BinaryInput.Unbounded.eraseTerm, Term.renameVariables, IndexShiftMachine.term,
    domainTerm, IndexShiftMachine.indices, List.map_map, Function.comp_def,
    PinSubstitutionMachine.variableEquiv]

theorem erase_input (enumeration : D ≃ Fin k) (q : Input Γ s)
    (pins : List (Fin q.declarations.length × D)) (G : SparsePolynomial D d) :
    BinaryInput.Unbounded.eraseInput (NumberedPinRemoval.input enumeration q pins G) =
      transform Γ enumeration G (BinaryInput.Unbounded.eraseInput q,
        pins.map (fun pin => (pin.1.val, pin.2))) := by
  have hcs :
      ((q.constraints.map (fun c => c.renameVariables (pinVariable (pinMapOfList pins)))).map
        (fun c => c.renameVariables (NumberedPinRemoval.variableEquiv enumeration q))).map
        BinaryInput.Unbounded.eraseConstraint =
      PinSubstitutionMachine.constraints enumeration
        (q.constraints.map BinaryInput.Unbounded.eraseConstraint,
          (q.declarations.length, pins.map (fun pin => (pin.1.val, pin.2)))) := by
    simp only [List.map_map, PinSubstitutionMachine.constraints, Function.comp_def,
      Constraint.renameVariables_rename]
    apply List.map_congr_left
    intro c _
    exact erase_translatedConstraint enumeration q pins c
  have hgadget :
      (((canonicalGadget Γ).constraints.map (fun c => c.renameVariables (Sum.inr : D → Fin q.declarations.length ⊕ D))).map
        (fun c => c.renameVariables (NumberedPinRemoval.variableEquiv enumeration q))).map
        BinaryInput.Unbounded.eraseConstraint =
      IndexShiftMachine.constraints (canonicalData Γ enumeration, q.declarations.length) := by
    simp only [List.map_map, IndexShiftMachine.constraints, canonicalData, Function.comp_def,
      Constraint.renameVariables_rename]
    apply List.map_congr_left
    intro c _
    exact erase_canonicalConstraint enumeration q c
  have hG : (G.renameVariables (NumberedPinRemoval.variableEquiv enumeration q ∘ Sum.inr)).terms.map
      BinaryInput.Unbounded.eraseTerm = IndexShiftMachine.terms (queryData enumeration G, q.declarations.length) := by
    simp only [SparsePolynomial.renameVariables, List.map_map, IndexShiftMachine.terms, queryData, Function.comp_def]
    apply List.map_congr_left
    intro t _
    exact erase_queryTerm enumeration q t
  simp only [BinaryInput.Unbounded.eraseInput, NumberedPinRemoval.input, NumberedPinRemoval.declarations,
    pinRemovalInstance, Instance.renameVariables, Instance.append, Input.instance, List.map_append,
    transform]
  refine Prod.ext rfl (Prod.ext ?_ ?_)
  · exact congrArg₂ List.append hcs hgadget
  · by_cases hc : PinConsistencyMachine.check (pins.map (fun pin => (pin.1.val, pin.2))) = true
    · simp only [NumberedPinRemoval.query, hc, if_true, hG]
    · have hf : PinConsistencyMachine.check (pins.map (fun pin => (pin.1.val, pin.2))) = false :=
        Bool.eq_false_iff.mpr hc
      simp only [NumberedPinRemoval.query, hf, Bool.false_eq_true, if_false,
        NumberedPinRemoval.zeroQuery, List.map_nil]

theorem encoded_on_input (enumeration : D ≃ Fin k) (q : Input Γ s)
    (pins : List (Fin q.declarations.length × D)) (G : SparsePolynomial D d) :
    transformEncoded Γ enumeration G ((BinaryInput.inputCodec Γ s).encode q,
      pins.map (fun pin => (pin.1.val, pin.2))) =
        (BinaryInput.inputCodec Γ d).encode (NumberedPinRemoval.input enumeration q pins G) := by
  rw [BinaryInput.Unbounded.input_encode_erase Γ s q]
  simp only [transformEncoded, PrefixCodec.decode_encode, Option.getD_some]
  rw [← erase_input]
  exact (BinaryInput.Unbounded.input_encode_erase Γ d _).symm

theorem unsatisfiable_iff_encodedMembership (enumeration : D ≃ Fin k) (q : Input Γ s)
    (pins : List (Fin q.declarations.length × D)) (G : SparsePolynomial D d)
    (label : D → ℚ) (e : endomorphisms Γ)
    (hpins : ∀ x a, (x, a) ∈ pins → a ∈ Set.range e.val)
    (hidentity : MvPolynomial.eval label G.toMvPolynomial ≠ 0)
    (hrecovery : ∀ h : endomorphisms Γ,
      MvPolynomial.eval (label ∘ h.val) G.toMvPolynomial ≠ 0 →
        ∃ t : endomorphisms Γ, ∀ a ∈ Set.range e.val, t.val (h.val a) = a) :
    ¬PinListSatisfiable q.instance pins ↔
      transformEncoded Γ enumeration G ((BinaryInput.inputCodec Γ s).encode q,
        pins.map (fun pin => (pin.1.val, pin.2))) ∈ BinaryInput.membershipLanguage Γ d label := by
  rw [encoded_on_input, BinaryInput.encode_mem_membershipLanguage]
  exact NumberedPinRemoval.unsatisfiable_iff_mem enumeration q pins G label e hpins hidentity hrecovery

end ImpDichotomy.Complexity.PinRemovalMachine
