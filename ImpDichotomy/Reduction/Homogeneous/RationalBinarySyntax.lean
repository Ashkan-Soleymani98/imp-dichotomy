import ImpDichotomy.Reduction.Homogeneous.TableConstraints
import ImpDichotomy.Complexity.UnboundedInputValidation

/-! # Exact binary syntax for finite rational CSP instances

The existing checked input codec supplies explicit declarations and bounded
scopes. A finite Unit language supplies only the fixed relation arities;
its finite tables are irrelevant. The query field is required to be empty.
The actual semantics use the rational tables of the target language.
-/

namespace ImpDichotomy.Reduction.Homogeneous.RationalBinary

open Complexity
noncomputable section

def metadataLanguage (Λ : RationalLanguage) : ImpDichotomy.Language Unit where
  relationCount := Λ.relationCount
  arity := Λ.arity
  table _ := ∅

def constraint {Λ : RationalLanguage} {X : Type} (c : Constraint (metadataLanguage Λ) X) : RationalConstraint Λ X :=
  ⟨c.symbol,c.scope⟩

def finiteInstance {Λ : RationalLanguage} (q : Input (metadataLanguage Λ) 0) :
    RationalInstance Λ (Fin q.declarations.length) := ⟨q.constraints.map constraint⟩

def SAT (Λ : RationalLanguage) : Set Bits :=
  {bits | ∃ q : Input (metadataLanguage Λ) 0,(BinaryInput.inputCodec (metadataLanguage Λ) 0).decode bits=some q ∧
    q.polynomial.terms=[] ∧ (finiteInstance q).Solutions.Nonempty}

theorem encode_mem_SAT_iff {Λ : RationalLanguage} (q : Input (metadataLanguage Λ) 0) :
    (BinaryInput.inputCodec (metadataLanguage Λ) 0).encode q∈SAT Λ ↔
      q.polynomial.terms=[] ∧ (finiteInstance q).Solutions.Nonempty := by
  simp only [SAT,Set.mem_setOf_eq,PrefixCodec.decode_encode,Option.some.injEq]
  constructor
  · rintro ⟨q',hq',hp,hs⟩
    subst q'
    exact ⟨hp,hs⟩
  · rintro ⟨hp,hs⟩
    exact ⟨q,rfl,hp,hs⟩

def ofRationalConstraint {Λ : RationalLanguage} {X : Type} (c : RationalConstraint Λ X) : Constraint (metadataLanguage Λ) X :=
  ⟨c.symbol,c.scope⟩

def input {Λ : RationalLanguage} (decls : List Unit) (P : RationalInstance Λ (Fin decls.length)) : Input (metadataLanguage Λ) 0 :=
  ⟨decls,P.constraints.map ofRationalConstraint,⟨[]⟩⟩

theorem finiteInstance_input {Λ : RationalLanguage} (decls : List Unit) (P : RationalInstance Λ (Fin decls.length)) :
    finiteInstance (input decls P)=P := by
  cases P with
  | mk constraints =>
    simp only [finiteInstance,input,List.map_map]
    congr 1
    exact List.map_id' _

variable {D : Type} [Fintype D]

def sinkInstance (Γ : ImpDichotomy.Language D) (d : ℕ) (label : D → ℚ) :
    RationalInstance (fixedLanguage Γ d label) (Fin 1) :=
  ⟨[tableConstraint Γ d label (.inr (.inr false)) (fun _ : Fin 3 => 0),
    tableConstraint Γ d label (.inr (.inr true)) (fun _ : Fin 1 => 0)]⟩

theorem sink_unsatisfiable (Γ : ImpDichotomy.Language D) (d : ℕ) (label : D → ℚ) :
    ¬(sinkInstance Γ d label).Solutions.Nonempty := by
  rintro ⟨φ,hφ⟩
  have ha:=(tableConstraint_holds Γ d label (.inr (.inr false)) (fun _ : Fin 3 => (0 : Fin 1)) φ).mp
    (hφ _ (by simp [sinkInstance]))
  have hn:=(tableConstraint_holds Γ d label (.inr (.inr true)) (fun _ : Fin 1 => (0 : Fin 1)) φ).mp
    (hφ _ (by simp [sinkInstance]))
  change φ 0+φ 0=φ 0 at ha
  change φ 0≠0 at hn
  exact hn ((zero_gate _).mp ha)

def sinkInput (Γ : ImpDichotomy.Language D) (d : ℕ) (label : D → ℚ) :
    Input (metadataLanguage (fixedLanguage Γ d label)) 0 := input [()] (sinkInstance Γ d label)

def sinkBits (Γ : ImpDichotomy.Language D) (d : ℕ) (label : D → ℚ) : Bits :=
  (BinaryInput.inputCodec (metadataLanguage (fixedLanguage Γ d label)) 0).encode (sinkInput Γ d label)

theorem sinkBits_not_mem (Γ : ImpDichotomy.Language D) (d : ℕ) (label : D → ℚ) :
    sinkBits Γ d label∉SAT (fixedLanguage Γ d label) := by
  rw [sinkBits,encode_mem_SAT_iff]
  rintro ⟨_,hs⟩
  rw [sinkInput,finiteInstance_input] at hs
  exact sink_unsatisfiable Γ d label hs

end
end ImpDichotomy.Reduction.Homogeneous.RationalBinary
