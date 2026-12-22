import ImpDichotomy.Complexity.MachineIntEncoding

/-!
# Prefixing a fixed finite word on an actual machine

The header belongs to the fixed program, so its finitely many pushes occur
in one TM2 statement. The input is already on the output stack.
-/

namespace ImpDichotomy.Complexity

open Turing Computability

namespace PrependMachine

def pushPrefix {A : Type} : List A → TM2.Stmt (fun _ : Unit => A) Unit Unit →
    TM2.Stmt (fun _ : Unit => A) Unit Unit
  | [], q => q
  | a :: rest, q => pushPrefix rest (.push () (fun _ => a) q)

theorem pushPrefix_stepAux {A : Type} (header : List A)
    (q : TM2.Stmt (fun _ : Unit => A) Unit Unit) (tape : Unit → List A) :
    TM2.stepAux (pushPrefix header q) () tape =
      TM2.stepAux q () (fun _ => header ++ tape ()) := by
  induction header generalizing q tape with
  | nil =>
    change TM2.stepAux q () tape = TM2.stepAux q () (fun _ => tape ())
    congr 1
  | cons a rest ih =>
    rw [pushPrefix, ih]
    change TM2.stepAux q () (Function.update (fun _ => rest ++ tape ()) () (a :: (rest ++ tape ()))) = _
    congr 1

def computer {A : Type} [Fintype A] (header : List A) : FinTM2 where
  K := Unit
  k₀ := ()
  k₁ := ()
  Γ _ := A
  Γk₀Fin := inferInstance
  Λ := Unit
  main := ()
  σ := Unit
  initialState := ()
  m _ := pushPrefix header .halt

def computer_outputs {A : Type} [Fintype A] (header input : List A) :
    TM2OutputsInTime (computer header) input (some (header ++ input)) 1 := by
  refine ⟨⟨1, ?_⟩, le_refl _⟩
  change some (TM2.stepAux (pushPrefix header .halt) () (initList (computer header) input).stk) = _
  rw [pushPrefix_stepAux]
  apply congrArg some
  apply MachineComposition.MachineEmbedding.cfg_ext
  · rfl
  · rfl
  · funext u; cases u; rfl

end PrependMachine

noncomputable def prependListComputableInPolyTime {A : Type} [Fintype A] (header : List A) :
    TM2ComputableInPolyTime (listEncoding A) (listEncoding A) (fun input => header ++ input) where
  tm := PrependMachine.computer header
  inputAlphabet := Equiv.refl _
  outputAlphabet := Equiv.refl _
  time := 1
  outputsFun input := by
    change TM2OutputsInTime (PrependMachine.computer header) (input.map id)
      (some ((header ++ input).map id)) ((1 : Polynomial ℕ).eval input.length)
    simpa using PrependMachine.computer_outputs header input

noncomputable def natCastIntComputableInPolyTime :
    TM2ComputableInPolyTime finEncodingNatBool IntMagnitudeMachine.encoding (fun n : ℕ => (n : ℤ)) where
  tm := PrependMachine.computer [false]
  inputAlphabet := Equiv.refl _
  outputAlphabet := Equiv.refl _
  time := 1
  outputsFun n := by
    change TM2OutputsInTime (PrependMachine.computer [false]) ((encodeNat n).map id)
      (some ((IntMagnitudeMachine.encode (n : ℤ)).map id)) ((1 : Polynomial ℕ).eval (encodeNat n).length)
    simpa [IntMagnitudeMachine.encode, IntMagnitudeMachine.negative] using
      PrependMachine.computer_outputs [false] (encodeNat n)

end ImpDichotomy.Complexity
