import ImpDichotomy.Complexity.UnboundedInputCodec

/-!
# Exact validation of unbounded numbered input syntax

Validation checks relation names, scope arities, every variable position and
factor degree. Recovery retains declarations, coefficients, tuple order,
repeated positions and nullaries. Parse agreement holds for every bitstring
and suffix, not just encoded values. Machine compilation is separate.
-/

namespace ImpDichotomy.Complexity.BinaryInput.Unbounded

def ConstraintValid {D : Type} (Γ : Language D) (n : ℕ) (c : ConstraintData) : Prop :=
  if h : c.1 < Γ.relationCount then
    c.2.length = Γ.arity ⟨c.1, h⟩ ∧ ∀ i ∈ c.2, i < n
  else False

instance constraintValidDecidable {D : Type} (Γ : Language D) (n : ℕ) (c : ConstraintData) :
    Decidable (ConstraintValid Γ n c) := by
  unfold ConstraintValid
  split_ifs <;> infer_instance

def TermValid (n d : ℕ) (t : TermData) : Prop := t.2.length ≤ d ∧ ∀ i ∈ t.2, i < n

instance termValidDecidable (n d : ℕ) (t : TermData) : Decidable (TermValid n d t) := by
  unfold TermValid
  infer_instance

def Valid {D : Type} (Γ : Language D) (d : ℕ) (q : InputData) : Prop :=
  (∀ c ∈ q.2.1, ConstraintValid Γ q.1.length c) ∧ (∀ t ∈ q.2.2, TermValid q.1.length d t)

instance validDecidable {D : Type} (Γ : Language D) (d : ℕ) (q : InputData) : Decidable (Valid Γ d q) := by
  unfold Valid
  infer_instance

theorem ConstraintValid.name_lt {D : Type} {Γ : Language D} {n : ℕ} {c : ConstraintData}
    (h : ConstraintValid Γ n c) : c.1 < Γ.relationCount := by
  by_contra hn
  simpa only [ConstraintValid, dif_neg hn] using h

theorem ConstraintValid.arity {D : Type} {Γ : Language D} {n : ℕ} {c : ConstraintData}
    (h : ConstraintValid Γ n c) : c.2.length = Γ.arity ⟨c.1, h.name_lt⟩ := by
  have h' := h
  simp only [ConstraintValid, dif_pos h.name_lt] at h'
  exact h'.1

theorem ConstraintValid.indices {D : Type} {Γ : Language D} {n : ℕ} {c : ConstraintData}
    (h : ConstraintValid Γ n c) : ∀ i ∈ c.2, i < n := by
  have h' := h
  simp only [ConstraintValid, dif_pos h.name_lt] at h'
  exact h'.2

def recoverConstraint {D : Type} (Γ : Language D) (n : ℕ) (c : ConstraintData)
    (h : ConstraintValid Γ n c) : Constraint Γ (Fin n) where
  symbol := ⟨c.1, h.name_lt⟩
  scope i :=
    let j : Fin c.2.length := ⟨i.val, by rw [h.arity]; exact i.isLt⟩
    ⟨c.2.get j, h.indices _ (List.get_mem _ j)⟩

def recoverTerm (n d : ℕ) (t : TermData) (h : TermValid n d t) : Term (Fin n) d where
  coefficient := t.1
  factors := t.2.attach.map (fun i => ⟨i.val, h.2 i.val i.property⟩)
  degree_le := by simpa only [List.length_map, List.length_attach] using h.1

def recover {D : Type} (Γ : Language D) (d : ℕ) (q : InputData) (h : Valid Γ d q) : Input Γ d where
  declarations := q.1
  constraints := q.2.1.attach.map (fun c => recoverConstraint Γ q.1.length c.val (h.1 c.val c.property))
  polynomial := ⟨q.2.2.attach.map (fun t => recoverTerm q.1.length d t.val (h.2 t.val t.property))⟩

theorem erase_recoverConstraint {D : Type} (Γ : Language D) (n : ℕ) (c : ConstraintData)
    (h : ConstraintValid Γ n c) : eraseConstraint (recoverConstraint Γ n c h) = c := by
  apply Prod.ext
  · rfl
  · apply List.ext_getElem
    · simpa only [eraseConstraint, recoverConstraint, List.length_ofFn] using h.arity.symm
    · intro i hi hj
      simp only [eraseConstraint, recoverConstraint, List.getElem_ofFn, List.get_eq_getElem]

theorem erase_recoverTerm (n d : ℕ) (t : TermData) (h : TermValid n d t) :
    eraseTerm (recoverTerm n d t h) = t := by
  apply Prod.ext
  · rfl
  · simp [eraseTerm, recoverTerm, List.map_map, Function.comp_def]

theorem erase_recover {D : Type} (Γ : Language D) (d : ℕ) (q : InputData) (h : Valid Γ d q) :
    eraseInput (recover Γ d q h) = q := by
  apply Prod.ext
  · rfl
  · apply Prod.ext
    · simp [eraseInput, recover, List.map_map, Function.comp_def, erase_recoverConstraint,
        List.attach_map_subtype_val]
    · simp [eraseInput, recover, List.map_map, Function.comp_def, erase_recoverTerm,
        List.attach_map_subtype_val]

theorem constraintValid_erase {D : Type} (Γ : Language D) (n : ℕ) (c : Constraint Γ (Fin n)) :
    ConstraintValid Γ n (eraseConstraint c) := by
  simp only [ConstraintValid, eraseConstraint, dif_pos c.symbol.isLt, List.length_ofFn]
  constructor
  · trivial
  · intro i hi
    obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hi
    exact (c.scope j).isLt

theorem termValid_erase (n d : ℕ) (t : Term (Fin n) d) : TermValid n d (eraseTerm t) := by
  refine ⟨?_, ?_⟩
  · simpa only [eraseTerm, List.length_map] using t.degree_le
  · intro i hi
    obtain ⟨j, _, rfl⟩ := List.mem_map.mp hi
    exact j.isLt

theorem valid_erase {D : Type} (Γ : Language D) (d : ℕ) (q : Input Γ d) : Valid Γ d (eraseInput q) := by
  constructor
  · intro c hc
    obtain ⟨original, _, rfl⟩ := List.mem_map.mp hc
    exact constraintValid_erase Γ _ original
  · intro t ht
    obtain ⟨original, _, rfl⟩ := List.mem_map.mp ht
    exact termValid_erase _ _ original

def validate {D : Type} (Γ : Language D) (d : ℕ) (q : InputData) : Option (Input Γ d) :=
  if h : Valid Γ d q then some (recover Γ d q h) else none

theorem validate_erase {D : Type} (Γ : Language D) (d : ℕ) (q : Input Γ d) :
    validate Γ d (eraseInput q) = some q := by
  rw [validate, dif_pos (valid_erase Γ d q)]
  apply congrArg some
  apply eraseInput_injective Γ d
  exact erase_recover Γ d _ _

theorem erase_of_validate {D : Type} (Γ : Language D) (d : ℕ) (raw : InputData) (q : Input Γ d)
    (h : validate Γ d raw = some q) : eraseInput q = raw := by
  by_cases hv : Valid Γ d raw
  · have heq : recover Γ d raw hv = q := by simpa only [validate, dif_pos hv, Option.some.injEq] using h
    rw [← heq]
    exact erase_recover Γ d raw hv
  · simp only [validate, dif_neg hv, reduceCtorEq] at h

theorem input_parse_eq_validated {D : Type} (Γ : Language D) (d : ℕ) (input : Bits) :
    (BinaryInput.inputCodec Γ d).parse input = PrefixCodec.validatedParse inputCodec (validate Γ d) input :=
  PrefixCodec.parse_eq_validatedParse _ _ (BinaryInput.inputCodec_exact Γ d) inputCodec_exact
    eraseInput (validate Γ d) (input_encode_erase Γ d) (validate_erase Γ d) (erase_of_validate Γ d) input

theorem input_decode_eq_validated {D : Type} (Γ : Language D) (d : ℕ) (input : Bits) :
    (BinaryInput.inputCodec Γ d).decode input = (inputCodec.decode input).bind (validate Γ d) := by
  unfold PrefixCodec.decode
  rw [input_parse_eq_validated Γ d input]
  cases hp : inputCodec.parse input with
  | none => simp [PrefixCodec.validatedParse, hp]
  | some result =>
    rcases result with ⟨raw, suffix⟩
    cases hv : validate Γ d raw <;> by_cases hs : suffix = [] <;>
      simp [PrefixCodec.validatedParse, hp, hv, hs]

end ImpDichotomy.Complexity.BinaryInput.Unbounded
