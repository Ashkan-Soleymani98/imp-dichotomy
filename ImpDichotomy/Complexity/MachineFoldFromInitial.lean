import ImpDichotomy.Complexity.MachineAssignedPolynomial

/-! # Actual finite-machine folds from one fixed initial state

Only states reached from the specified initial accumulator need the proved
size bound. The underlying framed TM2 program is the existing fold machine;
its pointwise execution theorem is instantiated directly on these inputs.
An actual initializer writes the fixed state, so the external input is just
the encoded list. This is useful when arbitrary initial data need not satisfy
an algorithm's mathematical invariant.
-/

namespace ImpDichotomy.Complexity.FoldMachine

open Turing Computability MachineComposition

variable {A S : Type}

def initializedEncoding (ea : FinEncoding A) (es : FinEncoding S) (initial : S) : FinEncoding (List A) where
  Γ := (inputEncoding ea es).Γ
  encode xs := (inputEncoding ea es).encode (xs,initial)
  decode word := ((inputEncoding ea es).decode word).map Prod.fst
  decode_encode xs := by rw [(inputEncoding ea es).decode_encode]; rfl
  ΓFin := (inputEncoding ea es).ΓFin

def InitialPrefixSizeBound (ea : FinEncoding A) (es : FinEncoding S) (step : A × S → S)
    (initial : S) (bound : Polynomial ℕ) : Prop :=
  ∀ xs before after : List A, xs = before ++ after →
    (es.encode (fold step before initial)).length ≤
      bound.eval ((initializedEncoding ea es initial).encode xs).length

noncomputable def initial_computer_outputs (ea : FinEncoding A) (es : FinEncoding S) (step : A × S → S)
    (hf : TM2ComputableInPolyTime (ProductMachine.encoding ea es) es step) (default : es.Γ)
    (initial : S) (bound : Polynomial ℕ) (hsize : InitialPrefixSizeBound ea es step initial bound) (xs : List A) :
    letI := ea.ΓFin
    letI := es.ΓFin
    TM2OutputsInTime (computer hf.tm hf.inputAlphabet hf.outputAlphabet default)
      ((initializedEncoding ea es initial).encode xs) (some (es.encode (fold step xs initial)))
      (((Polynomial.X+1)*(hf.time.comp (Polynomial.X+bound+1)+20*(Polynomial.X+bound+1))+
        10*(Polynomial.X+1)).eval ((initializedEncoding ea es initial).encode xs).length) := by
  letI := ea.ΓFin
  letI := es.ΓFin
  let n := ((initializedEncoding ea es initial).encode xs).length
  have hn : n = (encodeList ea xs).length+(es.encode initial).length+1 :=
    ProductMachine.encoding_length _ _ _
  have hlist : (encodeList ea xs).length ≤ n := by omega
  have hcount : xs.length ≤ n := (length_le_encodeList_length ea xs).trans hlist
  have hitems : ∀ a ∈ xs, (ea.encode a).length ≤ n :=
    fun a ha => (item_length_le_encodeList_length ea xs a ha).trans hlist
  have hstates : ∀ before after : List A, xs = before ++ after →
      (es.encode (fold step before initial)).length ≤ bound.eval n := hsize xs
  have hinitial := initialize_run hf.tm hf.inputAlphabet hf.outputAlphabet default (encodeList ea xs) (es.encode initial)
  have hloop := bounded_loop_run ea es step hf default xs initial n (bound.eval n) hitems hstates
  have h := EvalsToInTime.trans (computer hf.tm hf.inputAlphabet hf.outputAlphabet default).step
    _ _ _ _ _ hinitial hloop
  refine ⟨h.toEvalsTo, h.steps_le_m.trans ?_⟩
  have hcountMul : xs.length*iterationBudget hf.time n (bound.eval n) ≤ n*iterationBudget hf.time n (bound.eval n) :=
    Nat.mul_le_mul_right _ hcount
  simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_comp, Polynomial.eval_ofNat,
    Polynomial.eval_one, Polynomial.eval_X]
  change xs.length*iterationBudget hf.time n (bound.eval n)+1+
      (2*((encodeList ea xs).length+(es.encode initial).length)+4) ≤
    (n+1)*iterationBudget hf.time n (bound.eval n)+10*(n+1)
  rw [Nat.add_mul, Nat.one_mul]
  omega

noncomputable def initializedComputableInPolyTime (ea : FinEncoding A) (es : FinEncoding S) (step : A × S → S)
    (hf : TM2ComputableInPolyTime (ProductMachine.encoding ea es) es step) (initial : S)
    (bound : Polynomial ℕ) (hsize : InitialPrefixSizeBound ea es step initial bound) :
    TM2ComputableInPolyTime (initializedEncoding ea es initial) es (fun xs => fold step xs initial) := by
  classical
  letI := ea.ΓFin
  letI := es.ΓFin
  by_cases hG : Nonempty es.Γ
  · exact {
      tm := computer hf.tm hf.inputAlphabet hf.outputAlphabet hG.some
      inputAlphabet := Equiv.refl _
      outputAlphabet := Equiv.refl _
      time := (Polynomial.X+1)*(hf.time.comp (Polynomial.X+bound+1)+20*(Polynomial.X+bound+1))+10*(Polynomial.X+1)
      outputsFun xs := by
        change TM2OutputsInTime (computer hf.tm hf.inputAlphabet hf.outputAlphabet hG.some)
          (((initializedEncoding ea es initial).encode xs).map id)
          (some ((es.encode (fold step xs initial)).map id)) _
        simpa only [List.map_id] using initial_computer_outputs ea es step hf hG.some initial bound hsize xs
    }
  · apply emptyEncodedOutputComputableInPolyTime
    intro xs
    cases hw : es.encode (fold step xs initial) with
    | nil => rfl
    | cons a _ => exact False.elim (hG ⟨a⟩)

end FoldMachine

open Turing Computability MachineComposition

/-- Genuine fixed-initial fold compilation without a size premise for
unreachable arbitrary initial states. -/
noncomputable def foldFromInitialComputableInPolyTime {A S : Type}
    (ea : FinEncoding A) (es : FinEncoding S) (step : A × S → S) (initial : S)
    (hf : TM2ComputableInPolyTime (ProductMachine.encoding ea es) es step)
    (bound : Polynomial ℕ) (hsize : FoldMachine.InitialPrefixSizeBound ea es step initial bound) :
    TM2ComputableInPolyTime (FoldMachine.listEncoding ea) es (fun xs => FoldMachine.fold step xs initial) := by
  have hi := fanoutComputableInPolyTime FoldMachine.ListSymbol.separator
    (idComputableInPolyTime (FoldMachine.listEncoding ea))
    (constantEncodedComputableInPolyTime (FoldMachine.listEncoding ea) es initial)
  have hinit : TM2ComputableInPolyTime (FoldMachine.listEncoding ea)
      (FoldMachine.initializedEncoding ea es initial) id := {
    tm := hi.tm
    inputAlphabet := hi.inputAlphabet
    outputAlphabet := hi.outputAlphabet
    time := hi.time
    outputsFun xs := hi.outputsFun xs
  }
  simpa only [Function.comp_def] using MachineComposition.comp hinit
    (FoldMachine.initializedComputableInPolyTime ea es step hf initial bound hsize)

end ImpDichotomy.Complexity
