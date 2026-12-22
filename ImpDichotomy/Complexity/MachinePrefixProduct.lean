import ImpDichotomy.Complexity.MachinePrefixProductSources

/-!
# Actual polynomial-time composition of two prefix parsers

Both source machines run inside disjoint framed stack embeddings. The
first parsed value stays on a work stack while the second machine parses
the exact returned suffix. Rejection erases every provisional value.
-/

namespace ImpDichotomy.Complexity.ProductParserMachine

open Turing Computability MachineComposition PrefixParserMachine

def pairBudget (ka kb : ℕ) (pa pb : Polynomial ℕ) (n : ℕ) : ℕ :=
  pa.eval n + pb.eval n + 20 * (n + ListParserMachine.payloadBound ka pa n +
    ListParserMachine.payloadBound kb pb n + 1)

noncomputable def pairPolynomial (ka kb : ℕ) (pa pb : Polynomial ℕ) : Polynomial ℕ :=
  pa + pb + 20 * (Polynomial.X + (Polynomial.X + Polynomial.C ka * pa) +
    (Polynomial.X + Polynomial.C kb * pb) + 1)

@[simp] theorem pairPolynomial_eval (ka kb : ℕ) (pa pb : Polynomial ℕ) (n : ℕ) :
    (pairPolynomial ka kb pa pb).eval n = pairBudget ka kb pa pb n := by
  simp [pairPolynomial, pairBudget, ListParserMachine.payloadBound]

variable {X Y : Type} (eX : FinEncoding X) (eY : FinEncoding Y)
variable (C : PrefixCodec X) (D : PrefixCodec Y)
variable (hf : TM2ComputableInPolyTime bitsEncoding (resultEncoding eX) C.parse)
variable (hg : TM2ComputableInPolyTime bitsEncoding (resultEncoding eY) D.parse)

local notation "M" => computer hf.tm hg.tm hf.inputAlphabet hf.outputAlphabet hg.inputAlphabet hg.outputAlphabet

private def oneStep {start finish : (M).Cfg} (h : (M).step start = some finish) :
    EvalsToInTime (M).step start (some finish) 1 := ⟨⟨1, h⟩, le_refl _⟩

private def within {start : (M).Cfg} {finish : Option (M).Cfg} {m n : ℕ}
    (h : EvalsToInTime (M).step start finish m) (hle : m ≤ n) :
    EvalsToInTime (M).step start finish n := ⟨h.toEvalsTo, h.steps_le_m.trans hle⟩

noncomputable def computer_outputs (hC : C.Exact) (hD : D.Exact) (input : Bits) :
    TM2OutputsInTime M (input.map hf.inputAlphabet.symm)
      (some (encodeResult (ProductMachine.encoding eX eY) ((C.prod D).parse input)))
      (pairBudget (pushBound hf.tm) (pushBound hg.tm) hf.time hg.time input.length) := by
  have hstart := first_run hf.tm hg.tm hf.inputAlphabet hf.outputAlphabet hg.inputAlphabet hg.outputAlphabet
    input (encodeResult eX (C.parse input)) (hf.time.eval input.length) (hf.outputsFun input)
  have hi : initList M (input.map hf.inputAlphabet.symm) =
      firstInputCfg hf.tm hg.tm hf.inputAlphabet hf.outputAlphabet hg.inputAlphabet hg.outputAlphabet input :=
    init_eq_cfg hf.tm hg.tm hf.inputAlphabet hf.outputAlphabet hg.inputAlphabet hg.outputAlphabet input
  change EvalsToInTime (M).step (initList M (input.map hf.inputAlphabet.symm)) _ _
  rw [hi]
  cases hp : C.parse input with
  | none =>
    simp only [hp, encodeResult_none] at hstart
    have hfailure := oneStep eX eY C D hf hg
      (firstInspect_failure_step hf.tm hg.tm hf.inputAlphabet hf.outputAlphabet hg.inputAlphabet hg.outputAlphabet)
    have h1 := EvalsToInTime.trans (M).step _ _ _ _ _ hstart hfailure
    have h := EvalsToInTime.trans (M).step _ _ _ _ _ h1
      (fail_run hf.tm hg.tm hf.inputAlphabet hf.outputAlphabet hg.inputAlphabet hg.outputAlphabet [])
    have hb : 0 + 1 + (1 + hf.time.eval input.length) ≤
        pairBudget (pushBound hf.tm) (pushBound hg.tm) hf.time hg.time input.length := by
      dsimp [pairBudget]
      omega
    simpa only [PrefixCodec.prod, hp, Option.bind_none, encodeResult_none] using within eX eY C D hf hg h hb
  | some pair =>
    rcases pair with ⟨x, middle⟩
    have hmiddle := suffix_length_le_of_exact hC input x middle hp
    have hvx := ListParserMachine.payload_length_le eX C hf input x middle input.length hp (le_refl _)
    have htime := SerialProgram.natPolynomial_eval_monotone hg.time hmiddle
    change hg.time.eval middle.length ≤ hg.time.eval input.length at htime
    simp only [hp, encodeResult_some] at hstart
    have hparsed := parsedFirst_run hf.tm hg.tm hf.inputAlphabet hf.outputAlphabet hg.inputAlphabet hg.outputAlphabet
      (eX.encode x) middle
    have h1 := EvalsToInTime.trans (M).step _ _ _ _ _ hstart hparsed
    have hsecond := second_run hf.tm hg.tm hf.inputAlphabet hf.outputAlphabet hg.inputAlphabet hg.outputAlphabet
      middle (encodeResult eY (D.parse middle)) ((eX.encode x).map (fun v => .letter (.left v))).reverse
      (hg.time.eval middle.length) (hg.outputsFun middle)
    have h2 := EvalsToInTime.trans (M).step _ _ _ _ _ h1 hsecond
    cases hq : D.parse middle with
    | none =>
      simp only [hq, encodeResult_none] at h2
      have hinspect := oneStep eX eY C D hf hg
        (secondInspect_failure_step hf.tm hg.tm hf.inputAlphabet hf.outputAlphabet hg.inputAlphabet hg.outputAlphabet
          ((eX.encode x).map (fun v => .letter (.left v))).reverse)
      have h3 := EvalsToInTime.trans (M).step _ _ _ _ _ h2 hinspect
      have h := EvalsToInTime.trans (M).step _ _ _ _ _ h3
        (fail_run hf.tm hg.tm hf.inputAlphabet hf.outputAlphabet hg.inputAlphabet hg.outputAlphabet
          ((eX.encode x).map (fun v => .letter (.left v))).reverse)
      have hb : ((eX.encode x).map (fun v => (.letter (.left v) : ResultSymbol eX.Γ))).reverse.length + 1 +
          (1 + (hg.time.eval middle.length + ((eX.encode x).length + 2 * middle.length + 4 + hf.time.eval input.length))) ≤
          pairBudget (pushBound hf.tm) (pushBound hg.tm) hf.time hg.time input.length := by
        simp only [List.length_reverse, List.length_map]
        dsimp [pairBudget]
        omega
      simpa [PrefixCodec.prod, hp, hq, encodeResult_none] using
        within eX eY C D hf hg h hb
    | some pair =>
      rcases pair with ⟨y, suffix⟩
      have hsuffix := (suffix_length_le_of_exact hD middle y suffix hq).trans hmiddle
      have hvy := ListParserMachine.payload_length_le eY D hg middle y suffix input.length hq hmiddle
      simp only [hq, encodeResult_some] at h2
      have hparsed2 := parsedSecond_run hf.tm hg.tm hf.inputAlphabet hf.outputAlphabet hg.inputAlphabet hg.outputAlphabet
        (eX.encode x) (eY.encode y) suffix
      have h := EvalsToInTime.trans (M).step _ _ _ _ _ h2 hparsed2
      have hb : ((eX.encode x).length + 2 * (eY.encode y).length + 2 * suffix.length + 6) +
          (hg.time.eval middle.length + ((eX.encode x).length + 2 * middle.length + 4 + hf.time.eval input.length)) ≤
          pairBudget (pushBound hf.tm) (pushBound hg.tm) hf.time hg.time input.length := by
        dsimp [pairBudget]
        omega
      simpa [PrefixCodec.prod, hp, hq, encodeResult_some, ProductMachine.encoding,
        ProductMachine.encode, List.map_append, List.map_cons, List.map_map, Function.comp_def,
        List.append_assoc, List.cons_append] using within eX eY C D hf hg h hb

noncomputable def computableInPolyTime (hC : C.Exact) (hD : D.Exact) :
    TM2ComputableInPolyTime bitsEncoding (resultEncoding (ProductMachine.encoding eX eY)) (C.prod D).parse where
  tm := M
  inputAlphabet := hf.inputAlphabet
  outputAlphabet := Equiv.refl _
  time := pairPolynomial (pushBound hf.tm) (pushBound hg.tm) hf.time hg.time
  outputsFun input := by
    change TM2OutputsInTime M (input.map hf.inputAlphabet.symm)
      (some ((encodeResult (ProductMachine.encoding eX eY) ((C.prod D).parse input)).map id)) _
    simpa only [List.map_id, pairPolynomial_eval] using computer_outputs eX eY C D hf hg hC hD input

include hf hg in
theorem polynomialTime (hC : C.Exact) (hD : D.Exact) :
    PolynomialTime bitsEncoding (resultEncoding (ProductMachine.encoding eX eY)) (C.prod D).parse :=
  ⟨computableInPolyTime eX eY C D hf hg hC hD⟩

end ImpDichotomy.Complexity.ProductParserMachine
