import ImpDichotomy.Complexity.HomogeneousManifestCircuit
import ImpDichotomy.Complexity.HomogeneousManifestMonomials
import ImpDichotomy.Complexity.HomogeneousExpansionCorrectness

/-! # Every validated raw manifest has its literal finite-circuit semantics

The original finite instance is recovered from its checked syntax. Valid
whole monomial words obtain actual fixed-table presentations, and backwards
references obtain an actual shared circuit. The independently checked raw
binary writer emits precisely that circuit's bounded-degree polynomial.
These finite semantic witnesses are derived here; they are not inputs or
oracles of the machine program.
-/

namespace ImpDichotomy.Complexity.HomogeneousManifestSemantics

open Algorithm Reduction.Homogeneous HomogeneousCircuitMachine
open HomogeneousExpansionMachine HomogeneousManifestValidationMachine

variable {D : Type} {Γ : Language D} {d : ℕ} {q : Data}

def sourceValid (h : Valid Γ d q) : BinaryInput.Unbounded.Valid Γ d (q.1.1,(q.1.2,[])) :=
  ⟨h.1.1,fun t ht => False.elim (List.not_mem_nil ht)⟩

def source (h : Valid Γ d q) : Input Γ d :=
  BinaryInput.Unbounded.recover Γ d (q.1.1,(q.1.2,[])) (sourceValid h)

theorem source_erase (h : Valid Γ d q) :
    BinaryInput.Unbounded.eraseInput (source h)=(q.1.1,(q.1.2,[])) :=
  BinaryInput.Unbounded.erase_recover Γ d _ (sourceValid h)

noncomputable def selectedCircuit (h : Valid Γ d q) : Circuit (Fin (q.2.1.length+1)) q.2.2.1.length :=
  Classical.choose (exists_typedCircuit_of_valid h)

theorem selectedCircuit_spec (h : Valid Γ d q) (w : ℕ)
    (input : Fin (q.2.1.length+1) → Fin w → ℚ) :
    output ((q.2.2.1.map prepareGate,canonicalRows input),q.2.2.2)=
      RationalRowMachine.canonicalRow
        ((selectedCircuit h).output (boundedReference q.2.2.2 (output_bound_of_valid h)) input) :=
  Classical.choose_spec (exists_typedCircuit_of_valid h) w input

def inputRef {m : ℕ} : Fin (m+1) → Unit ⊕ Fin m := Fin.cases (.inl ()) Sum.inr

theorem inputAt_eq_comp {V : Type} {m : ℕ} (v : Unit ⊕ Fin m → V) : inputAt v=v ∘ inputRef := by
  funext i
  refine Fin.cases ?_ (fun j => ?_) i <;>
    simp only [inputAt,inputRef,Function.comp_apply,Fin.cons_zero,Fin.cons_succ,Fin.cases_zero,Fin.cases_succ]

noncomputable def query (h : Valid Γ d q) : CircuitQuery (Fin q.1.1.length) d where
  monomialCount := q.2.1.length
  monomials := HomogeneousManifestMonomials.family q.2.1 h.2.1
  gateCount := q.2.2.1.length
  circuit := (selectedCircuit h).relabelInputs inputRef
  outputRef := Sum.map inputRef id (boundedReference q.2.2.2 (output_bound_of_valid h))

theorem vector_eq (h : Valid Γ d q) :
    vector d q=RationalRowMachine.canonicalRow (query h).outputCoefficientVector := by
  have hi:=HomogeneousManifestMonomials.initial_family q.2.1 h.2.1
  change HomogeneousCircuitInputMachine.initial
    (q.2.1,MonomialCodeMachine.codes d (List.replicate q.1.1.length ()))=
      canonicalRows (inputAt (query h).inputCoefficientVectors) at hi
  rw [←units_eq_replicate q.1.1] at hi
  rw [vector,hi,selectedCircuit_spec]
  change RationalRowMachine.canonicalRow
      ((selectedCircuit h).output (boundedReference q.2.2.2 (output_bound_of_valid h)) (inputAt (query h).inputCoefficientVectors))=
    RationalRowMachine.canonicalRow
      (((selectedCircuit h).relabelInputs inputRef).output
        (Sum.map inputRef id (boundedReference q.2.2.2 (output_bound_of_valid h))) (query h).inputCoefficientVectors)
  rw [Circuit.output_relabelInputs,inputAt_eq_comp]

noncomputable def decoded (h : Valid Γ d q) : Input Γ d where
  declarations := q.1.1
  constraints := (source h).constraints
  polynomial := coefficientQuery (query h).outputCoefficientVector

theorem write_eq_erase (h : Valid Γ d q) : write d q=BinaryInput.Unbounded.eraseInput (decoded h) := by
  have hc:=congrArg (fun raw : BinaryInput.Unbounded.InputData => raw.2.1) (source_erase h)
  rw [write,vector_eq h,terms_canonical_declarations]
  apply Prod.ext
  · rfl
  · apply Prod.ext
    · exact hc.symm
    · rfl

theorem binary_eq (h : Valid Γ d q) : binary d q=(BinaryInput.inputCodec Γ d).encode (decoded h) := by
  rw [binary,write_eq_erase h,←BinaryInput.Unbounded.input_encode_erase]

theorem decoded_polynomial (h : Valid Γ d q) :
    (decoded h).polynomial.toMvPolynomial=(query h).polynomial := (query h).coefficientQuery_output_polynomial

@[simp] theorem decoded_instance (h : Valid Γ d q) : (decoded h).instance=(source h).instance := rfl

def Satisfiable [Fintype D] (label : D → ℚ) (h : Valid Γ d q) : Prop :=
  ∃ v : EncodingValues (query h),EncodedSatisfies (source h).instance label (query h) v

theorem binary_correct [Fintype D] (label : D → ℚ) (hinj : Function.Injective label) (h : Valid Γ d q) :
    binary d q∈BinaryInput.nonmembershipLanguage Γ d label ↔ Satisfiable label h := by
  rw [binary_eq h,BinaryInput.encode_mem_nonmembershipLanguage,decoded_instance,decoded_polynomial]
  exact ((query h).encoded_satisfiable_iff (source h).instance label hinj).symm

end ImpDichotomy.Complexity.HomogeneousManifestSemantics
