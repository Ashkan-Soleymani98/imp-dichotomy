import ImpDichotomy.Complexity.MachineNatDivision
import ImpDichotomy.Complexity.MachineFiniteDataLookup
import ImpDichotomy.Complexity.MachineFiniteFieldRows

/-! # Genuine binary natural casts into a fixed prime field -/

namespace ImpDichotomy.Complexity.NatPrimeResidueMachine

open Turing Computability MachineComposition

variable (p : ℕ) [Fact p.Prime]

noncomputable def computableInPolyTime :
    TM2ComputableInPolyTime finEncodingNatBool (singletonEncoding (ZMod p)) (fun n : ℕ => (n : ZMod p)) := by
  have hi := idComputableInPolyTime finEncodingNatBool
  have hp := constantEncodedComputableInPolyTime finEncodingNatBool finEncodingNatBool p
  have hm := MachineComposition.comp (fanoutComputableInPolyTime false hi hp) NatDivisionMachine.remainderComputableInPolyTime
  have hl := FiniteDataLookupMachine.computableInPolyTime (singletonEncoding (ZMod p)) (0 : ZMod p)
    (fun i : Fin p => (i.val : ZMod p)) 0
  have h := MachineComposition.comp hm hl
  have heq : (fun n : ℕ => FiniteDataLookupMachine.lookup (fun i : Fin p => (i.val : ZMod p)) 0 (n%p))=
      (fun n : ℕ => (n : ZMod p)) := by
    funext n
    have he := FiniteDataLookupMachine.lookup_name (fun i : Fin p => (i.val : ZMod p)) 0
      ⟨n%p,Nat.mod_lt n (Fact.out : p.Prime).pos⟩
    simpa only [ZMod.natCast_mod] using he
  simpa only [Function.comp_def,id_eq,heq] using h

end ImpDichotomy.Complexity.NatPrimeResidueMachine
