import ImpDichotomy.Complexity.MachineFiniteAlphabetLookup
import ImpDichotomy.Complexity.MachineFiniteData

/-! # Actual fixed functions on finite encoded input types

The finite dictionary consists only of fixed program words. This extends the
singleton-symbol emitter to arbitrary source encodings, using the checked
finite-alphabet word scanner, rather than executing a Lean function in one
machine step. The source and output words are still scanned and emitted.
-/

namespace ImpDichotomy.Complexity.FiniteEncodedFunctionMachine

open Turing Computability MachineComposition

variable {A B : Type} [Fintype A]

noncomputable def table (ea : FinEncoding A) : FiniteAlphabetLookupMachine.Table ea.Γ A := by
  classical
  exact (Finset.univ : Finset A).toList.map (fun a => (ea.encode a,a))

theorem lookup_encode (ea : FinEncoding A) (a : A) :
    letI : Fintype ea.Γ := ea.ΓFin
    letI : DecidableEq ea.Γ := Classical.decEq _
    FiniteAlphabetLookupMachine.lookup (table ea) (ea.encode a)=some a := by
  classical
  letI := ea.ΓFin
  apply FiniteAlphabetLookupMachine.lookup_of_unique
  · exact List.mem_map.mpr ⟨a,by simp,rfl⟩
  · intro b hb
    obtain ⟨a',_,he⟩:=List.mem_map.mp hb
    have ha : a'=a := ea.toEncoding.encode_injective (congrArg Prod.fst he)
    exact (congrArg Prod.snd he).symm.trans ha

noncomputable def computableInPolyTime (ea : FinEncoding A) (eb : FinEncoding B)
    (blank : eb.Γ) (fallback : B) (f : A → B) : TM2ComputableInPolyTime ea eb f := by
  classical
  letI := ea.ΓFin
  have hw := MachineComposition.comp (encodingWordComputableInPolyTime ea)
    (FiniteAlphabetLookupMachine.computableInPolyTime (table ea))
  have he := finiteInputFunctionComputableInPolyTime eb blank (fun a : Option A => a.elim fallback f)
  have h := MachineComposition.comp hw he
  simpa only [Function.comp_def,lookup_encode,Option.elim_some] using h

end ImpDichotomy.Complexity.FiniteEncodedFunctionMachine
