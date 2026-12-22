import ImpDichotomy.Complexity.MachineScopedInstanceProjection
import ImpDichotomy.Complexity.MachineArcConsistency

/-! # Actual initial distinct-variable scoped-table construction

The fixed language tables are emitted by the genuine finite dictionary
program. Every supplied scope and table row is then processed on stacks:
repeated positions must agree, and rows are projected onto sorted distinct
variables. No constraint is removed, including nullaries. All declarations
produce both an active variable and a full current domain.
-/

namespace ImpDichotomy.Complexity.InitialScopedInstanceMachine

open Turing Computability MachineComposition

variable {D : Type} [Fintype D] [DecidableEq D]

def constraintInputEncoding := ProductMachine.encoding RawConstraintMachine.constraintEncoding
  (DomainTableMachine.encoding (D := D))

noncomputable def constraint (Γ : Language D)
    (data : BinaryInput.Unbounded.ConstraintData × List (Finset D)) : ScopedTableMachine.ConstraintData (D := D) :=
  ScopedProjectionMachine.project ((data.1.2,ArcSupportMachine.tuples Γ data.1.1),(data.2,data.1.2))

noncomputable def constraintComputableInPolyTime (Γ : Language D) :
    TM2ComputableInPolyTime (constraintInputEncoding (D := D)) (ScopedTableMachine.constraintEncoding (D := D))
      (constraint Γ) := by
  have hc := productFirstTotalComputableInPolyTime RawConstraintMachine.constraintEncoding (DomainTableMachine.encoding (D := D))
  have hd := productSecondTotalComputableInPolyTime RawConstraintMachine.constraintEncoding (DomainTableMachine.encoding (D := D))
  have hn := MachineComposition.comp hc (productFirstTotalComputableInPolyTime finEncodingNatBool FiniteSupportMachine.encoding)
  have hs := MachineComposition.comp hc (productSecondTotalComputableInPolyTime finEncodingNatBool FiniteSupportMachine.encoding)
  have ht := MachineComposition.comp hn (ArcSupportMachine.tuplesComputableInPolyTime Γ)
  have he := fanoutComputableInPolyTime ProductMachine.Symbol.separator
    (fanoutComputableInPolyTime ProductMachine.Symbol.separator hs ht)
    (fanoutComputableInPolyTime ProductMachine.Symbol.separator hd hs)
  exact MachineComposition.comp he (ScopedProjectionMachine.computableInPolyTime (D := D))

noncomputable def initial (Γ : Language D) (raw : BinaryInput.Unbounded.InputData) : ScopedInstanceMachine.Data (D := D) :=
  let domains := raw.1.map (fun _ => (Finset.univ : Finset D))
  (UnitVectorMachine.indices raw.1,(domains,raw.2.1.map (fun c => constraint Γ (c,domains))))

noncomputable def initialComputableInPolyTime (Γ : Language D) :
    TM2ComputableInPolyTime UnboundedParserMachine.inputEncoding (ScopedInstanceMachine.encoding (D := D)) (initial Γ) := by
  have hd := productFirstTotalComputableInPolyTime UnboundedParserMachine.declarationEncoding
    (ProductMachine.encoding UnboundedParserMachine.constraintListEncoding UnboundedParserMachine.termListEncoding)
  have hu := encodedListMapComputableInPolyTime PrefixParserMachine.unitEncoding (singletonEncoding Unit)
    (fun _ : Unit => ()) (constantEncodedComputableInPolyTime PrefixParserMachine.unitEncoding (singletonEncoding Unit) ())
  have hconvert : TM2ComputableInPolyTime UnboundedParserMachine.declarationEncoding UnitVectorMachine.columnsEncoding id := by
    have he : (fun _ : Unit => ())=id := by funext u; cases u; rfl
    simpa only [he,List.map_id_fun] using hu
  have hv := MachineComposition.comp (MachineComposition.comp hd hconvert) UnitVectorMachine.indicesComputableInPolyTime
  have hs := ArcConsistencyMachine.setupComputableInPolyTime (D := D)
  have hdomains := MachineComposition.comp hs (productSecondTotalComputableInPolyTime
    ArcPassMachine.constraintsEncoding (DomainTableMachine.encoding (D := D)))
  have hconstraints := MachineComposition.comp hs
    (encodedListMapWithContextComputableInPolyTime RawConstraintMachine.constraintEncoding
      (ScopedTableMachine.constraintEncoding (D := D)) (DomainTableMachine.encoding (D := D))
      (constraint Γ) (constraintComputableInPolyTime Γ))
  exact fanoutComputableInPolyTime ProductMachine.Symbol.separator hv
    (fanoutComputableInPolyTime ProductMachine.Symbol.separator hdomains hconstraints)

def empty : ScopedInstanceMachine.Data (D := D) := ([],([],[]))

noncomputable def parse (Γ : Language D) (d : ℕ) (bits : Bits) : Bool × ScopedInstanceMachine.Data (D := D) :=
  (InputValidationMachine.bitsCheck Γ d bits,
    if InputValidationMachine.bitsCheck Γ d bits then
      initial Γ ((BinaryInput.Unbounded.inputCodec.decode bits).getD ([],([],[])))
    else empty)

def outputEncoding := ProductMachine.encoding finEncodingBoolBool (ScopedInstanceMachine.encoding (D := D))

noncomputable def computableInPolyTime (Γ : Language D) (d : ℕ) :
    TM2ComputableInPolyTime bitsEncoding (outputEncoding (D := D)) (parse Γ d) := by
  have hvalid := InputValidationMachine.bitsComputableInPolyTime Γ d
  have hdecode := MachineComposition.comp UnboundedParserMachine.decodeComputableInPolyTime
    (optionGetDComputableInPolyTime UnboundedParserMachine.inputEncoding ([],([],[])))
  have hy := MachineComposition.comp hdecode (initialComputableInPolyTime Γ)
  have hout := ConditionalMachine.branchComputableInPolyTime bitsEncoding (ScopedInstanceMachine.encoding (D := D)) false
    hvalid hy (constantEncodedComputableInPolyTime bitsEncoding (ScopedInstanceMachine.encoding (D := D)) empty)
  exact fanoutComputableInPolyTime false hvalid hout

theorem newScope_self (scope : List ℕ) :
    ScopeIntersectionMachine.intersection (scope,scope)=FiniteSupportMachine.normalize scope := by
  rw [ScopeIntersectionMachine.intersection]
  congr 1
  exact List.filter_eq_self.mpr (fun _ h => by simpa using h)

omit [Fintype D] in
theorem constraint_scope (Γ : Language D) (c : BinaryInput.Unbounded.ConstraintData) (domains : List (Finset D)) :
    (constraint Γ (c,domains)).1=FiniteSupportMachine.normalize c.2 :=
  newScope_self c.2

theorem constraints_length (Γ : Language D) (raw : BinaryInput.Unbounded.InputData) :
    (initial Γ raw).2.2.length=raw.2.1.length := List.length_map _

theorem domains_length (Γ : Language D) (raw : BinaryInput.Unbounded.InputData) :
    (initial Γ raw).2.1.length=raw.1.length := List.length_map _

theorem parse_invalid (Γ : Language D) (d : ℕ) (bits : Bits)
    (h : (BinaryInput.inputCodec Γ d).decode bits=none) : parse Γ d bits=(false,empty) := by
  simp only [parse,InputValidationMachine.bitsCheck_eq,h,Option.isSome_none,Bool.false_eq_true,if_false]

end ImpDichotomy.Complexity.InitialScopedInstanceMachine
