import ImpDichotomy.Complexity.MachineFiniteValueLookup
import ImpDichotomy.Complexity.MachineFiniteData

/-! # Actual decoding of a fixed finite family of binary words

A dictionary scanner stores only tails of the finitely many program keys.
An actual finite-data emitter unwraps the optional result. Injectivity of
the supplied code gives exact decoding; all other words receive the fixed
fallback. There is no arbitrary input word in finite control.
-/

namespace ImpDichotomy.Complexity.FiniteWordDecodeMachine

open Turing Computability MachineComposition

variable {A : Type} [Fintype A]

noncomputable def table (word : A → Bits) : List (Bits × A) := by
  classical
  exact (Finset.univ : Finset A).toList.map (fun a => (word a,a))

noncomputable def decode (word : A → Bits) (fallback : A) (bits : Bits) : A :=
  (FiniteValueLookupMachine.lookup (table word) bits).getD fallback

noncomputable def computableInPolyTime (word : A → Bits) (fallback : A) :
    TM2ComputableInPolyTime bitsEncoding (singletonEncoding A) (decode word fallback) := by
  have hd := FiniteValueLookupMachine.computableInPolyTime (table word)
  have hu := finiteInputFunctionComputableInPolyTime (singletonEncoding A) fallback
    (fun opt : Option A => opt.getD fallback)
  simpa only [Function.comp_def,decode] using MachineComposition.comp hd hu

theorem lookup_word (word : A → Bits) (hinj : Function.Injective word) (a : A) :
    FiniteValueLookupMachine.lookup (table word) (word a)=some a := by
  classical
  apply FiniteValueLookupMachine.lookup_of_unique
  · simp [table]
  · intro b hb
    obtain ⟨c,_,hc⟩ := List.mem_map.mp hb
    have he : c=a := hinj (congrArg Prod.fst hc)
    have hb' : c=b := congrArg Prod.snd hc
    exact hb'.symm.trans he

@[simp] theorem decode_word (word : A → Bits) (hinj : Function.Injective word) (fallback a : A) :
    decode word fallback (word a)=a := by
  rw [decode,lookup_word word hinj,Option.getD_some]

end ImpDichotomy.Complexity.FiniteWordDecodeMachine
