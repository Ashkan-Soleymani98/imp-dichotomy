import ImpDichotomy.Complexity.CSPInputLanguage
import ImpDichotomy.Complexity.UnboundedInputCodec
import ImpDichotomy.Reduction.Core

/-!
# Exact binary CSP equivalence under an induced homomorphic restriction

The format contains declarations, names, scopes and rational dummy query
data, but no domain values. Restricting fixed relation tables retains exactly
the same canonical words. A homomorphism into the induced domain and the
inclusion back give equality of the complete binary satisfiability languages,
so both many-one maps are the actual polynomial-time identity machine.
-/

namespace ImpDichotomy.Complexity.CSPCoreBinary

open Reduction

variable {D X : Type} [Fintype D] {Γ : Language D}

def restrictConstraint (A : Finset D) (c : Constraint Γ X) : Constraint (Γ.induced A) X :=
  ⟨c.symbol, c.scope⟩

def includeConstraint (A : Finset D) (c : Constraint (Γ.induced A) X) : Constraint Γ X :=
  ⟨c.symbol, c.scope⟩

def restrictInput (A : Finset D) (q : Input Γ 0) : Input (Γ.induced A) 0 :=
  ⟨q.declarations, q.constraints.map (restrictConstraint A), q.polynomial⟩

def includeInput (A : Finset D) (q : Input (Γ.induced A) 0) : Input Γ 0 :=
  ⟨q.declarations, q.constraints.map (includeConstraint A), q.polynomial⟩

theorem restrictConstraint_satisfied (A : Finset D) (c : Constraint Γ X) (a : X → A) :
    (restrictConstraint A c).Satisfied a ↔ c.Satisfied (fun x => (a x).val) :=
  mem_induced_table Γ A c.symbol (a ∘ c.scope)

theorem includeConstraint_satisfied (A : Finset D) (c : Constraint (Γ.induced A) X) (a : X → A) :
    c.Satisfied a ↔ (includeConstraint A c).Satisfied (fun x => (a x).val) :=
  mem_induced_table Γ A c.symbol (a ∘ c.scope)

theorem restrictInput_solutions (A : Finset D) (q : Input Γ 0) (a : Fin q.declarations.length → A) :
    a ∈ (restrictInput A q).instance.Solutions ↔ (fun x => (a x).val) ∈ q.instance.Solutions := by
  constructor
  · intro h c hc
    exact (restrictConstraint_satisfied A c a).mp (h _ (List.mem_map.mpr ⟨c, hc, rfl⟩))
  · intro h c hc
    obtain ⟨c₀, hc₀, rfl⟩ := List.mem_map.mp hc
    exact (restrictConstraint_satisfied A c₀ a).mpr (h _ hc₀)

theorem includeInput_solutions (A : Finset D) (q : Input (Γ.induced A) 0)
    (a : Fin q.declarations.length → A) :
    a ∈ q.instance.Solutions ↔ (fun x => (a x).val) ∈ (includeInput A q).instance.Solutions := by
  constructor
  · intro h c hc
    obtain ⟨c₀, hc₀, rfl⟩ := List.mem_map.mp hc
    exact (includeConstraint_satisfied A c₀ a).mp (h _ hc₀)
  · intro h c hc
    exact (includeConstraint_satisfied A c a).mpr (h _ (List.mem_map.mpr ⟨c, hc, rfl⟩))

theorem restrictInput_satisfiable (A : Finset D) (r : endomorphisms Γ) (hr : ∀ a, r.val a ∈ A)
    (q : Input Γ 0) : (restrictInput A q).instance.Solutions.Nonempty ↔ q.instance.Solutions.Nonempty := by
  constructor
  · rintro ⟨a, ha⟩
    exact ⟨fun x => (a x).val, (restrictInput_solutions A q a).mp ha⟩
  · rintro ⟨a, ha⟩
    let a' : Fin q.declarations.length → A := fun x => ⟨r.val (a x), hr (a x)⟩
    exact ⟨a', (restrictInput_solutions A q a').mpr (endomorphism_maps_solution r q.instance ha)⟩

theorem restrictInput_encode (A : Finset D) (q : Input Γ 0) :
    (BinaryInput.inputCodec (Γ.induced A) 0).encode (restrictInput A q) = (BinaryInput.inputCodec Γ 0).encode q := by
  rw [BinaryInput.Unbounded.input_encode_erase, BinaryInput.Unbounded.input_encode_erase]
  congr 1
  simp only [BinaryInput.Unbounded.eraseInput, restrictInput, List.map_map, Function.comp_def,
    BinaryInput.Unbounded.eraseConstraint, restrictConstraint]
  rfl

theorem includeInput_encode (A : Finset D) (q : Input (Γ.induced A) 0) :
    (BinaryInput.inputCodec Γ 0).encode (includeInput A q) = (BinaryInput.inputCodec (Γ.induced A) 0).encode q := by
  rw [BinaryInput.Unbounded.input_encode_erase, BinaryInput.Unbounded.input_encode_erase]
  congr 1
  simp only [BinaryInput.Unbounded.eraseInput, includeInput, List.map_map, Function.comp_def,
    BinaryInput.Unbounded.eraseConstraint, includeConstraint]
  rfl

theorem satisfiabilityLanguage_eq (A : Finset D) (r : endomorphisms Γ) (hr : ∀ a, r.val a ∈ A) :
    CSPBinary.satisfiabilityLanguage Γ = CSPBinary.satisfiabilityLanguage (Γ.induced A) := by
  ext bits
  constructor
  · rintro ⟨q, hq, hsat⟩
    refine ⟨restrictInput A q, ?_, (restrictInput_satisfiable A r hr q).mpr hsat⟩
    rw [(BinaryInput.input_decode_eq_some_iff Γ 0 bits q).mp hq, ← restrictInput_encode A q]
    exact BinaryInput.input_decode_encode _ _ _
  · rintro ⟨q, hq, a, ha⟩
    refine ⟨includeInput A q, ?_, fun x => (a x).val, (includeInput_solutions A q a).mp ha⟩
    rw [(BinaryInput.input_decode_eq_some_iff (Γ.induced A) 0 bits q).mp hq, ← includeInput_encode A q]
    exact BinaryInput.input_decode_encode _ _ _

noncomputable def restrictReduction (A : Finset D) (r : endomorphisms Γ) (hr : ∀ a, r.val a ∈ A) :
    ManyOneReduction (CSPBinary.satisfiabilityLanguage Γ) (CSPBinary.satisfiabilityLanguage (Γ.induced A)) where
  map := id
  time := ⟨Turing.idComputableInPolyTime bitsEncoding⟩
  correct bits := by rw [satisfiabilityLanguage_eq A r hr]; rfl

noncomputable def includeReduction (A : Finset D) (r : endomorphisms Γ) (hr : ∀ a, r.val a ∈ A) :
    ManyOneReduction (CSPBinary.satisfiabilityLanguage (Γ.induced A)) (CSPBinary.satisfiabilityLanguage Γ) where
  map := id
  time := ⟨Turing.idComputableInPolyTime bitsEncoding⟩
  correct bits := by rw [satisfiabilityLanguage_eq A r hr]; rfl

end ImpDichotomy.Complexity.CSPCoreBinary
