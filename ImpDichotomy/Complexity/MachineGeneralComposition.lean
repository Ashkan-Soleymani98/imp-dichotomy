import ImpDichotomy.Complexity.MachineEmbedding

/-!
# Composition using an identified intermediate stack

The finite stack space identifies the first output stack with the second input
stack. All other stacks are disjoint. The shared stack uses the intermediate
encoding alphabet; source instructions translate symbols by equivalences.
-/

namespace ImpDichotomy.Complexity.MachineComposition

open Turing Computability MachineEmbedding

namespace Join

theorem cast_map_equiv_cast {A B C D : Type} (h : B = C) (h' : List C = List D)
    (f : A → B) (xs : List A) :
    cast h' (xs.map ((Equiv.cast h) ∘ f)) =
      cast ((congrArg List h).trans h') (xs.map f) := by
  cases h
  rfl

def Index (a b : FinTM2) :=
  Option ({k : a.K // k ≠ a.k₁} ⊕ {k : b.K // k ≠ b.k₀})

instance indexDecidableEq (a b : FinTM2) : DecidableEq (Index a b) := by
  unfold Index
  infer_instance

instance indexFintype (a b : FinTM2) : Fintype (Index a b) := by
  letI := a.kFin
  letI := b.kFin
  unfold Index
  infer_instance

def alphabet (a b : FinTM2) (Mid : Type) : Index a b → Type
  | none => Mid
  | some (.inl k) => a.Γ k.val
  | some (.inr k) => b.Γ k.val

def index₁ (a b : FinTM2) (k : a.K) : Index a b :=
  if h : k = a.k₁ then none else some (.inl ⟨k, h⟩)

def index₂ (a b : FinTM2) (k : b.K) : Index a b :=
  if h : k = b.k₀ then none else some (.inr ⟨k, h⟩)

theorem index₁_injective (a b : FinTM2) : Function.Injective (index₁ a b) := by
  intro k l h
  by_cases hk : k = a.k₁ <;> by_cases hl : l = a.k₁
  · exact hk.trans hl.symm
  · simp [index₁, hk, hl] at h
  · simp [index₁, hk, hl] at h
  · unfold index₁ at h
    rw [dif_neg hk, dif_neg hl] at h
    exact congrArg Subtype.val (Sum.inl.inj (Option.some.inj h))

theorem index₂_injective (a b : FinTM2) : Function.Injective (index₂ a b) := by
  intro k l h
  by_cases hk : k = b.k₀ <;> by_cases hl : l = b.k₀
  · exact hk.trans hl.symm
  · simp [index₂, hk, hl] at h
  · simp [index₂, hk, hl] at h
  · unfold index₂ at h
    rw [dif_neg hk, dif_neg hl] at h
    exact congrArg Subtype.val (Sum.inr.inj (Option.some.inj h))

noncomputable def symbol₁ (a b : FinTM2) {Mid : Type}
    (outputAlphabet : a.Γ a.k₁ ≃ Mid) (k : a.K) :
    a.Γ k ≃ alphabet a b Mid (index₁ a b k) :=
  if h : k = a.k₁ then
    (Equiv.cast (congrArg a.Γ h)).trans
      (outputAlphabet.trans (Equiv.cast (by simp [index₁, h, alphabet])))
  else Equiv.cast (by simp [index₁, h, alphabet])

noncomputable def symbol₂ (a b : FinTM2) {Mid : Type}
    (inputAlphabet : b.Γ b.k₀ ≃ Mid) (k : b.K) :
    b.Γ k ≃ alphabet a b Mid (index₂ a b k) :=
  if h : k = b.k₀ then
    (Equiv.cast (congrArg b.Γ h)).trans
      (inputAlphabet.trans (Equiv.cast (by simp [index₂, h, alphabet])))
  else Equiv.cast (by simp [index₂, h, alphabet])

noncomputable def stacks₁ (a b : FinTM2) {Mid : Type}
    (outputAlphabet : a.Γ a.k₁ ≃ Mid) : Stacks a.Γ (alphabet a b Mid) where
  index := index₁ a b
  injective := index₁_injective a b
  symbol := symbol₁ a b outputAlphabet

noncomputable def stacks₂ (a b : FinTM2) {Mid : Type}
    (inputAlphabet : b.Γ b.k₀ ≃ Mid) : Stacks b.Γ (alphabet a b Mid) where
  index := index₂ a b
  injective := index₂_injective a b
  symbol := symbol₂ a b inputAlphabet

def state₁ (a b : FinTM2) : State a.σ (a.σ × b.σ) where
  embed v := (v, b.initialState)
  project := Prod.fst
  project_embed _ := rfl

def state₂ (a b : FinTM2) : State b.σ (a.σ × b.σ) where
  embed v := (a.initialState, v)
  project := Prod.snd
  project_embed _ := rfl

noncomputable def program (a b : FinTM2) {Mid : Type} [Fintype Mid]
    (outputAlphabet : a.Γ a.k₁ ≃ Mid) (inputAlphabet : b.Γ b.k₀ ≃ Mid) :
    SerialProgram := by
  letI := a.σFin
  letI := b.σFin
  exact
    { K := Index a b
      kDecidableEq := inferInstance
      kFin := inferInstance
      Γ := alphabet a b Mid
      k₀ := index₁ a b a.k₀
      kMid := none
      k₁ := index₂ a b b.k₁
      Γk₀Fin := @Fintype.ofEquiv _ _ a.Γk₀Fin (symbol₁ a b outputAlphabet a.k₀)
      ΓkMidFin := by change Fintype Mid; infer_instance
      Λ₁ := a.Λ
      Λ₂ := b.Λ
      Λ₁Fin := a.ΛFin
      Λ₂Fin := b.ΛFin
      main₁ := a.main
      main₂ := b.main
      σ := a.σ × b.σ
      σFin := inferInstance
      initialState := (a.initialState, b.initialState)
      m₁ l := compile (stacks₁ a b outputAlphabet) (state₁ a b) (a.m l)
      m₂ l := compile (stacks₂ a b inputAlphabet) (state₂ a b) (b.m l) }

noncomputable def outputsFirst (a b : FinTM2) {Mid : Type} [Fintype Mid]
    (outputAlphabet : a.Γ a.k₁ ≃ Mid) (inputAlphabet : b.Γ b.k₀ ≃ Mid)
    (input : List (a.Γ a.k₀)) (output : List (a.Γ a.k₁)) (m : ℕ)
    (h : TM2OutputsInTime a input (some output) m) :
    TM2OutputsInTime (program a b outputAlphabet inputAlphabet).first
      (input.map (symbol₁ a b outputAlphabet a.k₀))
      (some (output.map outputAlphabet)) m := by
  letI := a.σFin
  letI := b.σFin
  have hlift := MachineEmbedding.outputsInTime a (stacks₁ a b outputAlphabet)
    (state₁ a b) input output m h
  simpa [TM2OutputsInTime, FinTM2.step, MachineEmbedding.machine,
    SerialProgram.first, program, stacks₁, state₁, index₁, symbol₁, alphabet,
    initList, haltList, cast_map_equiv_cast] using hlift

noncomputable def outputsSecond (a b : FinTM2) {Mid : Type} [Fintype Mid]
    (outputAlphabet : a.Γ a.k₁ ≃ Mid) (inputAlphabet : b.Γ b.k₀ ≃ Mid)
    (input : List (b.Γ b.k₀)) (output : List (b.Γ b.k₁)) (m : ℕ)
    (h : TM2OutputsInTime b input (some output) m) :
    TM2OutputsInTime (program a b outputAlphabet inputAlphabet).second
      (input.map inputAlphabet)
      (some (output.map (symbol₂ a b inputAlphabet b.k₁))) m := by
  letI := a.σFin
  letI := b.σFin
  have hlift := MachineEmbedding.outputsInTime b (stacks₂ a b inputAlphabet)
    (state₂ a b) input output m h
  simpa [TM2OutputsInTime, FinTM2.step, MachineEmbedding.machine,
    SerialProgram.second, program, stacks₂, state₂, index₂, symbol₂, alphabet,
    initList, haltList, cast_map_equiv_cast] using hlift

end Join

/-- Checked general composition of two finite TM2 polynomial-time witnesses.
The construction identifies their intermediate stacks through the encoding
alphabet and invokes the proved serial-machine runtime bound. -/
noncomputable def comp {A B C : Type} {ea : FinEncoding A} {eb : FinEncoding B}
    {ec : FinEncoding C} {f : A → B} {g : B → C}
    (h₁ : TM2ComputableInPolyTime ea eb f) (h₂ : TM2ComputableInPolyTime eb ec g) :
    TM2ComputableInPolyTime ea ec (g ∘ f) := by
  letI := eb.ΓFin
  let P := Join.program h₁.tm h₂.tm h₁.outputAlphabet h₂.inputAlphabet
  let ein : P.Γ P.k₀ ≃ ea.Γ :=
    (Join.symbol₁ h₁.tm h₂.tm h₁.outputAlphabet h₁.tm.k₀).symm.trans h₁.inputAlphabet
  let eout : P.Γ P.k₁ ≃ ec.Γ :=
    (Join.symbol₂ h₁.tm h₂.tm h₂.inputAlphabet h₂.tm.k₁).symm.trans h₂.outputAlphabet
  refine P.computableInPolyTime ea eb ec f g ein (Equiv.refl _) eout h₁.time h₂.time ?_ ?_
  · intro a
    have h := Join.outputsFirst h₁.tm h₂.tm h₁.outputAlphabet h₂.inputAlphabet
      _ _ _ (h₁.outputsFun a)
    change TM2OutputsInTime P.first
      ((ea.encode a).map (fun x => Join.symbol₁ h₁.tm h₂.tm h₁.outputAlphabet h₁.tm.k₀
        (h₁.inputAlphabet.symm x)))
      (some ((eb.encode (f a)).map id)) (h₁.time.eval (ea.encode a).length)
    simpa [List.map_map, Function.comp_def] using h
  · intro b
    have h := Join.outputsSecond h₁.tm h₂.tm h₁.outputAlphabet h₂.inputAlphabet
      _ _ _ (h₂.outputsFun b)
    change TM2OutputsInTime P.second ((eb.encode b).map id)
      (some ((ec.encode (g b)).map (fun x =>
        Join.symbol₂ h₁.tm h₂.tm h₂.inputAlphabet h₂.tm.k₁ (h₂.outputAlphabet.symm x))))
      (h₂.time.eval (eb.encode b).length)
    simpa [List.map_map, Function.comp_def] using h

end ImpDichotomy.Complexity.MachineComposition
