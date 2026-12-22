import ImpDichotomy.Complexity.HomogeneousCircuitCodec
import ImpDichotomy.Complexity.HomogeneousCircuitInputCorrectness
import ImpDichotomy.Complexity.HomogeneousCircuitRelabel
import ImpDichotomy.Complexity.UnboundedInputValidation
import ImpDichotomy.Reduction.Homogeneous.RestrictedEncodingSemantics

/-! # The inverse binary writer decodes every displayed shared circuit exactly

On a manifest of an actual restricted circuit query the polynomial emitted
by the unconditional binary program is literally its coefficient expansion.
Its original finite constraints and declarations remain unchanged. This
represented-input theorem does not classify arbitrary unvalidated manifests.
-/

namespace ImpDichotomy.Complexity.HomogeneousExpansionMachine

open Algorithm Reduction.Homogeneous HomogeneousCircuitMachine

variable {D : Type} {Γ : Language D} {d : ℕ}

def unprepareGate (g : Gate) : RawGate := (if g.1 then 1 else 0,g.2)

@[simp] theorem prepareGate_unprepareGate (g : Gate) : prepareGate (unprepareGate g)=g := by
  rcases g with ⟨b,payload⟩
  cases b <;> rfl

def numberedCircuit {n d : ℕ} (Q : CircuitQuery (Fin n) d) : Circuit (Fin (Q.monomialCount+1)) Q.gateCount :=
  Q.circuit.relabelInputs inputIndex

def numberedOutput {n d : ℕ} (Q : CircuitQuery (Fin n) d) : Fin (Q.monomialCount+1) ⊕ Fin Q.gateCount :=
  Sum.map inputIndex id Q.outputRef

def ofQuery (q : Input Γ d) (Q : CircuitQuery (Fin q.declarations.length) d) : Data :=
  ((q.declarations,q.constraints.map BinaryInput.Unbounded.eraseConstraint),
    (List.ofFn (fun i => (Q.monomials i).factorWord),
      ((encodeCircuit (numberedCircuit Q)).map unprepareGate,reference (numberedOutput Q))))

noncomputable def decoded (q : Input Γ d) (Q : CircuitQuery (Fin q.declarations.length) d) : Input Γ d :=
  ⟨q.declarations,q.constraints,coefficientQuery Q.outputCoefficientVector⟩

theorem units_eq_replicate (xs : List Unit) : xs=List.replicate xs.length () := by
  induction xs with
  | nil => rfl
  | cons x xs ih => cases x; simp only [List.length_cons,List.replicate_succ,←ih]

theorem vector_ofQuery (q : Input Γ d) (Q : CircuitQuery (Fin q.declarations.length) d) :
    vector d (ofQuery q Q)=RationalRowMachine.canonicalRow Q.outputCoefficientVector := by
  unfold vector ofQuery
  simp only [List.map_map,Function.comp_def,prepareGate_unprepareGate,List.map_id']
  have hi:=HomogeneousCircuitInputMachine.initial_query Q
  rw [←units_eq_replicate q.declarations] at hi
  rw [hi,output_encodeCircuit]
  unfold numberedCircuit numberedOutput
  rw [Circuit.output_relabelInputs,inputAt_comp_inputIndex]
  rfl

theorem terms_canonical_declarations (decls : List Unit) (r : LinearAlgebra.Row (finiteMonomials decls.length d).length) :
    CoefficientPolynomialMachine.terms d (decls,RationalRowMachine.canonicalRow r)=
      (coefficientQuery r).terms.map IndexedPolynomialMachine.prepareTerm := by
  have h:=CoefficientPolynomialMachine.terms_canonical r
  rw [←units_eq_replicate decls] at h
  exact h

theorem write_ofQuery (q : Input Γ d) (Q : CircuitQuery (Fin q.declarations.length) d) :
    write d (ofQuery q Q)=BinaryInput.Unbounded.eraseInput (decoded q Q) := by
  rw [write,vector_ofQuery,terms_canonical_declarations]
  rfl

theorem binaryMap_ofQuery (q : Input Γ d) (Q : CircuitQuery (Fin q.declarations.length) d) :
    binaryMap d (codec.encode (ofQuery q Q))=(BinaryInput.inputCodec Γ d).encode (decoded q Q) := by
  rw [binaryMap_encode,binary,write_ofQuery,←BinaryInput.Unbounded.input_encode_erase]

theorem decoded_polynomial (q : Input Γ d) (Q : CircuitQuery (Fin q.declarations.length) d) :
    (decoded q Q).polynomial.toMvPolynomial=Q.polynomial := Q.coefficientQuery_output_polynomial

@[simp] theorem decoded_instance (q : Input Γ d) (Q : CircuitQuery (Fin q.declarations.length) d) :
    (decoded q Q).instance=q.instance := rfl

theorem binaryMap_ofQuery_correct [Fintype D] (label : D → ℚ) (hinj : Function.Injective label)
    (q : Input Γ d) (Q : CircuitQuery (Fin q.declarations.length) d) :
    binaryMap d (codec.encode (ofQuery q Q))∈BinaryInput.nonmembershipLanguage Γ d label ↔
      ∃ v : EncodingValues Q,EncodedSatisfies q.instance label Q v := by
  rw [binaryMap_ofQuery,BinaryInput.encode_mem_nonmembershipLanguage,decoded_instance,decoded_polynomial]
  exact Q.encoded_satisfiable_iff q.instance label hinj |>.symm

end ImpDichotomy.Complexity.HomogeneousExpansionMachine
