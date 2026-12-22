import ImpDichotomy.Complexity.MachineFiniteWords

/-!
# Fixed functions from a finite input carrier to encoded data

Only finitely many fixed output words occur. The actual finite-word emitter
compiles them into a machine; the size of each word belongs to the fixed
program rather than the varying input. This applies to rational domain labels.
-/

namespace ImpDichotomy.Complexity

open Turing Computability

noncomputable def finiteInputFunctionComputableInPolyTime {A B : Type} [Fintype A]
    (eb : FinEncoding B) (defaultLetter : eb.Γ) (f : A → B) :
    TM2ComputableInPolyTime (singletonEncoding A) eb f := by
  classical
  letI := eb.ΓFin
  letI : Inhabited eb.Γ := ⟨defaultLetter⟩
  let alphabet := (Finset.univ : Finset A).toList
  have complete : ∀ a : A, a ∈ alphabet := by intro a; simp [alphabet]
  have h := FiniteWordMachine.computableInPolyTime (fun a => eb.encode (f a)) alphabet complete
  exact {
    tm := h.tm
    inputAlphabet := h.inputAlphabet
    outputAlphabet := h.outputAlphabet
    time := h.time
    outputsFun a := h.outputsFun a
  }

end ImpDichotomy.Complexity
