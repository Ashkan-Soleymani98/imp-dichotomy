import ImpDichotomy.Complexity.MachineComposition

/-!
# Sequential composition on a shared TM2 stack space

Two finite TM2 programs sharing stack alphabets, internal state, and initial
state can be joined without copying when the first output stack is the second
input stack. The constructed finite machine uses disjoint labels. Its first
program's halt jumps directly to the second program's entry point.

This is a checked special case of composition. Transport of arbitrary machines
to a common stack space and alphabet-converting transfer remain separate work.
-/

namespace ImpDichotomy.Complexity.MachineComposition

open Turing Computability

structure SerialProgram where
  K : Type
  kDecidableEq : DecidableEq K
  kFin : Fintype K
  Γ : K → Type
  k₀ : K
  kMid : K
  k₁ : K
  Γk₀Fin : Fintype (Γ k₀)
  ΓkMidFin : Fintype (Γ kMid)
  Λ₁ : Type
  Λ₂ : Type
  Λ₁Fin : Fintype Λ₁
  Λ₂Fin : Fintype Λ₂
  main₁ : Λ₁
  main₂ : Λ₂
  σ : Type
  σFin : Fintype σ
  initialState : σ
  m₁ : Λ₁ → Turing.TM2.Stmt Γ Λ₁ σ
  m₂ : Λ₂ → Turing.TM2.Stmt Γ Λ₂ σ

attribute [instance] SerialProgram.kDecidableEq SerialProgram.kFin
  SerialProgram.Γk₀Fin SerialProgram.ΓkMidFin SerialProgram.Λ₁Fin
  SerialProgram.Λ₂Fin SerialProgram.σFin

namespace SerialProgram

def first (P : SerialProgram) : FinTM2 where
  K := P.K
  k₀ := P.k₀
  k₁ := P.kMid
  Γ := P.Γ
  Λ := P.Λ₁
  main := P.main₁
  σ := P.σ
  initialState := P.initialState
  m := P.m₁

def second (P : SerialProgram) : FinTM2 where
  K := P.K
  k₀ := P.kMid
  k₁ := P.k₁
  Γ := P.Γ
  Λ := P.Λ₂
  main := P.main₂
  σ := P.σ
  initialState := P.initialState
  m := P.m₂

def program (P : SerialProgram) : P.Λ₁ ⊕ P.Λ₂ →
    Turing.TM2.Stmt P.Γ (P.Λ₁ ⊕ P.Λ₂) P.σ
  | .inl l => TM2.translate Sum.inl (some (Sum.inr P.main₂)) (P.m₁ l)
  | .inr l => TM2.translate Sum.inr none (P.m₂ l)

def serial (P : SerialProgram) : FinTM2 where
  K := P.K
  k₀ := P.k₀
  k₁ := P.k₁
  Γ := P.Γ
  Λ := P.Λ₁ ⊕ P.Λ₂
  main := Sum.inl P.main₁
  σ := P.σ
  initialState := P.initialState
  m := P.program

theorem first_init (P : SerialProgram) (input : List (P.Γ P.k₀)) :
    TM2.liftCfg Sum.inl (some (Sum.inr P.main₂)) (initList P.first input) =
      initList P.serial input := rfl

theorem handoff (P : SerialProgram) (middle : List (P.Γ P.kMid)) :
    TM2.liftCfg Sum.inl (some (Sum.inr P.main₂)) (haltList P.first middle) =
      TM2.liftCfg Sum.inr none (initList P.second middle) := rfl

theorem second_halt (P : SerialProgram) (output : List (P.Γ P.k₁)) :
    TM2.liftCfg Sum.inr (none : Option (P.Λ₁ ⊕ P.Λ₂)) (haltList P.second output) =
      haltList P.serial output := rfl

def outputsInTime (P : SerialProgram) (input : List (P.Γ P.k₀))
    (middle : List (P.Γ P.kMid)) (output : List (P.Γ P.k₁)) (m₁ m₂ : ℕ)
    (h₁ : TM2OutputsInTime P.first input (some middle) m₁)
    (h₂ : TM2OutputsInTime P.second middle (some output) m₂) :
    TM2OutputsInTime P.serial input (some output) (m₂ + m₁) := by
  let hf := simulate_evalsToInTime P.first.step P.serial.step
    (TM2.liftCfg Sum.inl (some (Sum.inr P.main₂)))
    (fun a b h => TM2.translate_step Sum.inl (some (Sum.inr P.main₂))
      P.m₁ P.program (fun _ => rfl) a b h)
    (initList P.first input) (haltList P.first middle) m₁ h₁
  let hs := simulate_evalsToInTime P.second.step P.serial.step
    (TM2.liftCfg Sum.inr none)
    (fun a b h => TM2.translate_step Sum.inr none
      P.m₂ P.program (fun _ => rfl) a b h)
    (initList P.second middle) (haltList P.second output) m₂ h₂
  rw [P.first_init input, P.handoff middle] at hf
  rw [P.second_halt output] at hs
  exact EvalsToInTime.trans P.serial.step m₁ m₂ _ _ _ hf hs

theorem natPolynomial_eval_monotone (p : Polynomial ℕ) : Monotone p.eval := by
  intro a b hab
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simpa using Nat.add_le_add hp hq
  | monomial n c => simpa using Nat.mul_le_mul_left c (Nat.pow_le_pow_left hab n)

/-- A genuine machine polynomial-time certificate for the sequential program.
The intermediate encoding uses the shared stack alphabet on both sides. -/
noncomputable def computableInPolyTime (P : SerialProgram) {A B C : Type}
    (ea : FinEncoding A) (eb : FinEncoding B) (ec : FinEncoding C)
    (f : A → B) (g : B → C)
    (inputAlphabet : P.Γ P.k₀ ≃ ea.Γ)
    (middleAlphabet : P.Γ P.kMid ≃ eb.Γ)
    (outputAlphabet : P.Γ P.k₁ ≃ ec.Γ)
    (p₁ p₂ : Polynomial ℕ)
    (h₁ : ∀ a, TM2OutputsInTime P.first
      ((ea.encode a).map inputAlphabet.invFun)
      (some ((eb.encode (f a)).map middleAlphabet.invFun))
      (p₁.eval (ea.encode a).length))
    (h₂ : ∀ b, TM2OutputsInTime P.second
      ((eb.encode b).map middleAlphabet.invFun)
      (some ((ec.encode (g b)).map outputAlphabet.invFun))
      (p₂.eval (eb.encode b).length)) : TM2ComputableInPolyTime ea ec (g ∘ f) where
  tm := P.serial
  inputAlphabet := inputAlphabet
  outputAlphabet := outputAlphabet
  time := p₂.comp (Polynomial.X + Polynomial.C (pushBound P.first) * p₁) + p₁
  outputsFun a := by
    let q : Polynomial ℕ := Polynomial.X + Polynomial.C (pushBound P.first) * p₁
    have hlength : (eb.encode (f a)).length ≤ q.eval (ea.encode a).length := by
      have hb := outputsInTime_length P.first
        ((ea.encode a).map inputAlphabet.invFun)
        ((eb.encode (f a)).map middleAlphabet.invFun)
        (p₁.eval (ea.encode a).length) (h₁ a)
      simpa [q, Nat.mul_comm] using hb
    let hrun := P.outputsInTime _ _ _ _ _ (h₁ a) (h₂ (f a))
    refine ⟨hrun.toEvalsTo, hrun.steps_le_m.trans ?_⟩
    have ht := natPolynomial_eval_monotone p₂ hlength
    simpa [q, Polynomial.eval_comp] using Nat.add_le_add_right ht (p₁.eval (ea.encode a).length)

end SerialProgram

end ImpDichotomy.Complexity.MachineComposition
