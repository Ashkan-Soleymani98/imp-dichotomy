import ImpDichotomy.Complexity.HomogeneousManifestSemantics

/-! # A genuine all-word inverse reduction for the restricted manifest syntax

Invalid encodings and invalid roles map to a fixed zero query. Accepted
manifests expand to the exact original finite-instance polynomial query.
The source satisfiability predicate is the actual rational table/circuit
semantics derived from the manifest, not unrestricted rational CSP SAT.
-/

namespace ImpDichotomy.Complexity.HomogeneousInverseReduction

open Turing Computability MachineComposition
open HomogeneousExpansionMachine HomogeneousManifestValidationMachine

variable {D : Type} [Fintype D]

def language (Γ : Language D) (d : ℕ) (label : D → ℚ) : DecisionLanguage :=
  {bits | ∃ raw,codec.decode bits=some raw ∧ ∃ h : Valid Γ d raw,
    HomogeneousManifestSemantics.Satisfiable label h}

def zeroInput (Γ : Language D) (d : ℕ) : Input Γ d := ⟨[],[],⟨[]⟩⟩
def sink (Γ : Language D) (d : ℕ) : Bits := (BinaryInput.inputCodec Γ d).encode (zeroInput Γ d)

theorem sink_rejects (Γ : Language D) (d : ℕ) (label : D → ℚ) :
    sink Γ d∉BinaryInput.nonmembershipLanguage Γ d label := by
  rw [sink,BinaryInput.encode_mem_nonmembershipLanguage]
  intro hn
  apply hn
  change (0 : MvPolynomial (Fin 0) ℚ)∈_
  exact Ideal.zero_mem _

def map (Γ : Language D) (d : ℕ) (bits : Bits) : Bits :=
  if bitsCheck Γ d bits then binaryMap d bits else sink Γ d

noncomputable def computableInPolyTime (Γ : Language D) (d : ℕ) :
    TM2ComputableInPolyTime bitsEncoding bitsEncoding (map Γ d) :=
  ConditionalMachine.branchComputableInPolyTime bitsEncoding bitsEncoding false
    (bitsComputableInPolyTime Γ d) (binaryMapComputableInPolyTime d)
    (constantEncodedComputableInPolyTime bitsEncoding bitsEncoding (sink Γ d))

theorem map_of_decoded (Γ : Language D) (d : ℕ) (bits : Bits) (raw : Data)
    (hdecode : codec.decode bits=some raw) (h : Valid Γ d raw) : map Γ d bits=binary d raw := by
  have hb:= (bitsCheck_eq_true_iff Γ d bits).mpr ⟨raw,hdecode,h⟩
  simp only [map,hb,↓reduceIte,binaryMap,hdecode,Option.getD_some]

theorem map_invalid (Γ : Language D) (d : ℕ) (bits : Bits) (hb : bitsCheck Γ d bits=false) :
    map Γ d bits=sink Γ d := by simp only [map,hb,Bool.false_eq_true,↓reduceIte]

theorem correct (Γ : Language D) (d : ℕ) (label : D → ℚ) (hinj : Function.Injective label) (bits : Bits) :
    bits∈language Γ d label ↔ map Γ d bits∈BinaryInput.nonmembershipLanguage Γ d label := by
  constructor
  · rintro ⟨raw,hr,h,hsat⟩
    rw [map_of_decoded Γ d bits raw hr h]
    exact (HomogeneousManifestSemantics.binary_correct label hinj h).mpr hsat
  · intro ht
    cases hb : bitsCheck Γ d bits with
    | false =>
      rw [map_invalid Γ d bits hb] at ht
      exact False.elim (sink_rejects Γ d label ht)
    | true =>
      obtain ⟨raw,hr,h⟩:=(bitsCheck_eq_true_iff Γ d bits).mp hb
      rw [map_of_decoded Γ d bits raw hr h] at ht
      exact ⟨raw,hr,h,(HomogeneousManifestSemantics.binary_correct label hinj h).mp ht⟩

noncomputable def reduction (Γ : Language D) (d : ℕ) (label : D → ℚ) (hinj : Function.Injective label) :
    ManyOneReduction (language Γ d label) (BinaryInput.nonmembershipLanguage Γ d label) where
  map := map Γ d
  time := ⟨computableInPolyTime Γ d⟩
  correct := correct Γ d label hinj

theorem encode_mem_language (Γ : Language D) (d : ℕ) (label : D → ℚ) (raw : Data) (h : Valid Γ d raw) :
    codec.encode raw∈language Γ d label ↔ HomogeneousManifestSemantics.Satisfiable label h := by
  constructor
  · rintro ⟨other,he,ho,hs⟩
    have heq : raw=other := Option.some.inj ((codec.decode_encode raw).symm.trans he)
    subst other
    exact hs
  · intro hs
    exact ⟨raw,codec.decode_encode raw,h,hs⟩

end ImpDichotomy.Complexity.HomogeneousInverseReduction
