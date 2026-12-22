import ImpDichotomy.Complexity.MachineListOperations
import ImpDichotomy.Complexity.MachineFanout
import ImpDichotomy.Complexity.MachineConstantWord

/-! # Actual concatenation of a fixed finite family of list-output programs -/

namespace ImpDichotomy.Complexity.FiniteConcatenationMachine

open Turing Computability MachineComposition

variable {A : Type}

def run (programs : List (Bits → List A)) (bits : Bits) : List A := programs.flatMap (fun program => program bits)

noncomputable def computableInPolyTime (ea : FinEncoding A) (programs : List (Bits → List A))
    (htime : ∀ program ∈ programs, Nonempty (TM2ComputableInPolyTime bitsEncoding (FoldMachine.listEncoding ea) program)) :
    TM2ComputableInPolyTime bitsEncoding (FoldMachine.listEncoding ea) (run programs) := by
  induction programs with
  | nil => exact constantEncodedComputableInPolyTime bitsEncoding (FoldMachine.listEncoding ea) []
  | cons f rest ih =>
    have hf := Classical.choice (htime f List.mem_cons_self)
    have hr := ih (fun g hg => htime g (List.mem_cons_of_mem f hg))
    simpa only [run, List.flatMap_cons] using MachineComposition.comp
      (fanoutComputableInPolyTime false hf hr) (FoldMachine.appendComputableInPolyTime ea)

noncomputable def family {I : Type} [Fintype I] (programs : I → Bits → List A) (bits : Bits) : List A :=
  run ((Finset.univ : Finset I).toList.map programs) bits

noncomputable def familyComputableInPolyTime {I : Type} [Fintype I] (ea : FinEncoding A)
    (programs : I → Bits → List A)
    (htime : ∀ i, Nonempty (TM2ComputableInPolyTime bitsEncoding (FoldMachine.listEncoding ea) (programs i))) :
    TM2ComputableInPolyTime bitsEncoding (FoldMachine.listEncoding ea) (family programs) := by
  classical
  apply computableInPolyTime
  intro program hprogram
  obtain ⟨i, _, rfl⟩ := List.mem_map.mp hprogram
  exact htime i

theorem mem_family_iff {I : Type} [Fintype I] (programs : I → Bits → List A) (bits : Bits) (a : A) :
    a ∈ family programs bits ↔ ∃ i, a ∈ programs i bits := by
  classical
  simp [family, run]

end ImpDichotomy.Complexity.FiniteConcatenationMachine
