import ImpDichotomy.Complexity.MachineFoldIteration

/-!
# Folding with a proved bound on all actual prefix states

The source running time is its checked TM2 polynomial. A separate premise
bounds only the encoded sizes of the states attained at actual list prefixes.
-/

namespace ImpDichotomy.Complexity.FoldMachine

open Turing Computability MachineComposition

variable {A S : Type} (eA : FinEncoding A) (eS : FinEncoding S) (step : A × S → S)
variable (hf : TM2ComputableInPolyTime (ProductMachine.encoding eA eS) eS step) (default : eS.Γ)

def iterationBudget (time : Polynomial ℕ) (n width : ℕ) : ℕ :=
  time.eval (n + width + 1) + 20 * (n + width + 1)

noncomputable def bounded_loop_run (xs : List A) (s : S) (n width : ℕ)
    (hitems : ∀ a ∈ xs, (eA.encode a).length ≤ n)
    (hstates : ∀ before after : List A, xs = before ++ after →
      (eS.encode (fold step before s)).length ≤ width) :
    letI := eA.ΓFin
    letI := eS.ΓFin
    EvalsToInTime (computer hf.tm hf.inputAlphabet hf.outputAlphabet default).step
      (emptyCfg hf.tm hf.inputAlphabet hf.outputAlphabet default .collect [] [] (encodeList eA xs) [] [] (eS.encode s))
      (some (haltList (computer hf.tm hf.inputAlphabet hf.outputAlphabet default)
        (eS.encode (fold step xs s)))) (xs.length * iterationBudget hf.time n width + 1) := by
  letI := eA.ΓFin
  letI := eS.ΓFin
  induction xs generalizing s with
  | nil =>
    exact ⟨⟨1, collect_nil_step hf.tm hf.inputAlphabet hf.outputAlphabet default (eS.encode s)⟩, by simp⟩
  | cons a xs ih =>
    have hcurrent : (eS.encode s).length ≤ width := by simpa using hstates [] (a :: xs) rfl
    have hnext : (eS.encode (step (a, s))).length ≤ width := by simpa using hstates [a] xs rfl
    have hitem : (eA.encode a).length ≤ n := hitems a List.mem_cons_self
    have hpair : ((ProductMachine.encoding eA eS).encode (a, s)).length ≤ n + width + 1 := by
      rw [ProductMachine.encoding_length]
      change (eA.encode a).length + (eS.encode s).length + 1 ≤ n + width + 1
      omega
    have htime : hf.time.eval ((ProductMachine.encoding eA eS).encode (a, s)).length ≤
        hf.time.eval (n + width + 1) := SerialProgram.natPolynomial_eval_monotone hf.time hpair
    have hbody := typed_iteration_run eA eS step hf default a s (encodeList eA xs)
    have hbodyBound : 2 * (eA.encode a).length + 2 * (eS.encode s).length +
        2 * (eS.encode (step (a, s))).length +
        hf.time.eval ((ProductMachine.encoding eA eS).encode (a, s)).length + 6 ≤
        iterationBudget hf.time n width := by
      dsimp [iterationBudget]
      omega
    have htail := ih (step (a, s)) (fun b hb => hitems b (List.mem_cons_of_mem a hb))
      (fun before after hxs => by
        have h := hstates (a :: before) after (by simp only [List.cons_append]; rw [hxs])
        simpa only [fold_cons] using h)
    have h := EvalsToInTime.trans (computer hf.tm hf.inputAlphabet hf.outputAlphabet default).step
      _ _ _ _ _ hbody htail
    refine ⟨h.toEvalsTo, h.steps_le_m.trans ?_⟩
    simp only [List.length_cons, Nat.add_mul, Nat.one_mul]
    omega

noncomputable def computer_outputs (bound : Polynomial ℕ) (hsize : PrefixSizeBound eA eS step bound)
    (xs : List A) (s : S) :
    letI := eA.ΓFin
    letI := eS.ΓFin
    TM2OutputsInTime (computer hf.tm hf.inputAlphabet hf.outputAlphabet default)
      ((inputEncoding eA eS).encode (xs, s)) (some (eS.encode (fold step xs s)))
      (((Polynomial.X + 1) *
          (hf.time.comp (Polynomial.X + bound + 1) + 20 * (Polynomial.X + bound + 1)) +
          10 * (Polynomial.X + 1)).eval ((inputEncoding eA eS).encode (xs, s)).length) := by
  letI := eA.ΓFin
  letI := eS.ΓFin
  let n := ((inputEncoding eA eS).encode (xs, s)).length
  have hn : n = (encodeList eA xs).length + (eS.encode s).length + 1 := by
    exact ProductMachine.encoding_length (listEncoding eA) eS (xs, s)
  have hlist : (encodeList eA xs).length ≤ n := by omega
  have hcount : xs.length ≤ n := (length_le_encodeList_length eA xs).trans hlist
  have hitems : ∀ a ∈ xs, (eA.encode a).length ≤ n :=
    fun a ha => (item_length_le_encodeList_length eA xs a ha).trans hlist
  have hstates : ∀ before after : List A, xs = before ++ after →
      (eS.encode (fold step before s)).length ≤ bound.eval n := hsize xs s
  have hinitial := initialize_run hf.tm hf.inputAlphabet hf.outputAlphabet default (encodeList eA xs) (eS.encode s)
  have hloop := bounded_loop_run eA eS step hf default xs s n (bound.eval n) hitems hstates
  have h := EvalsToInTime.trans (computer hf.tm hf.inputAlphabet hf.outputAlphabet default).step
    _ _ _ _ _ hinitial hloop
  refine ⟨h.toEvalsTo, h.steps_le_m.trans ?_⟩
  have hcountMul : xs.length * iterationBudget hf.time n (bound.eval n) ≤
      n * iterationBudget hf.time n (bound.eval n) := Nat.mul_le_mul_right _ hcount
  simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_comp,
    Polynomial.eval_ofNat, Polynomial.eval_one, Polynomial.eval_X]
  change xs.length * iterationBudget hf.time n (bound.eval n) + 1 +
      (2 * ((encodeList eA xs).length + (eS.encode s).length) + 4) ≤
    (n + 1) * (hf.time.eval (n + bound.eval n + 1) + 20 * (n + bound.eval n + 1)) + 10 * (n + 1)
  change xs.length * iterationBudget hf.time n (bound.eval n) + 1 +
      (2 * ((encodeList eA xs).length + (eS.encode s).length) + 4) ≤
    (n + 1) * iterationBudget hf.time n (bound.eval n) + 10 * (n + 1)
  rw [Nat.add_mul, Nat.one_mul]
  omega

noncomputable def computableInPolyTimeOfDefault (bound : Polynomial ℕ)
    (hsize : PrefixSizeBound eA eS step bound) :
    TM2ComputableInPolyTime (inputEncoding eA eS) eS (fun pair => fold step pair.1 pair.2) := by
  letI := eA.ΓFin
  letI := eS.ΓFin
  exact {
    tm := computer hf.tm hf.inputAlphabet hf.outputAlphabet default
    inputAlphabet := Equiv.refl _
    outputAlphabet := Equiv.refl _
    time := (Polynomial.X + 1) *
      (hf.time.comp (Polynomial.X + bound + 1) + 20 * (Polynomial.X + bound + 1)) +
      10 * (Polynomial.X + 1)
    outputsFun pair := by
      change TM2OutputsInTime (computer hf.tm hf.inputAlphabet hf.outputAlphabet default)
        (((inputEncoding eA eS).encode pair).map id)
        (some ((eS.encode (fold step pair.1 pair.2)).map id)) _
      simpa only [List.map_id] using computer_outputs eA eS step hf default bound hsize pair.1 pair.2
  }

end ImpDichotomy.Complexity.FoldMachine
