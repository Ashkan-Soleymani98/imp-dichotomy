import ImpDichotomy.Complexity.MachineConstantTags

/-! # Actual fixed numbered dictionaries with arbitrary encoded values -/

namespace ImpDichotomy.Complexity.FiniteDataLookupMachine

open Turing Computability MachineComposition

variable {B : Type} {b : ℕ}

def lookup (table : Fin b → B) (fallback : B) (name : ℕ) : B :=
  match ConstantTagMachine.lookup 0 (id : Fin b → Fin b) name with
  | none => fallback
  | some i => table i

noncomputable def computableInPolyTime (eb : FinEncoding B) (blank : eb.Γ)
    (table : Fin b → B) (fallback : B) :
    TM2ComputableInPolyTime finEncodingNatBool eb (lookup table fallback) :=
  MachineComposition.comp (ConstantTagMachine.computableInPolyTime 0 (id : Fin b → Fin b))
    (finiteInputFunctionComputableInPolyTime eb blank
      (fun i : Option (Fin b) => match i with | none => fallback | some i => table i))

theorem lookup_name (table : Fin b → B) (fallback : B) (i : Fin b) :
    lookup table fallback i.val = table i := by
  unfold lookup
  rw [show i.val = 0 + i.val by omega, ConstantTagMachine.lookup_tag]
  rfl

end ImpDichotomy.Complexity.FiniteDataLookupMachine
