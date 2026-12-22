import ImpDichotomy.Complexity.MachineUniformMonomialRun
import ImpDichotomy.Complexity.MachineBooleanLists

/-! # Ordinary binary-parameter entry to the monomial catalogue machine

Zero parameters are replaced by (0,0) before either unary expansion. Both
zero cases have the singleton catalogue {1}, so even an enormous irrelevant
parameter incurs only its binary input cost. Positive parameters are expanded
by the checked output-sensitive binary-to-unary machine.
-/

namespace ImpDichotomy.Complexity.BinaryMonomialCatalogueMachine

open Turing Computability MachineComposition Algorithm MonomialMatrixMachine

def encoding := ProductMachine.encoding finEncodingNatBool finEncodingNatBool
def positive (pair : ℕ × ℕ) : Bool := decide (0<pair.1) && decide (0<pair.2)
def sanitize (pair : ℕ × ℕ) : ℕ × ℕ := if positive pair then pair else (0,0)

noncomputable def positiveComputableInPolyTime : TM2ComputableInPolyTime encoding finEncodingBoolBool positive := by
  have hn := productFirstTotalComputableInPolyTime finEncodingNatBool finEncodingNatBool
  have hd := productSecondTotalComputableInPolyTime finEncodingNatBool finEncodingNatBool
  have hz := constantEncodedComputableInPolyTime encoding finEncodingNatBool 0
  have hlt := MachineComposition.comp RawFractionMachine.natPairAdapter natLessThanComputableInPolyTime
  have hnp := MachineComposition.comp (fanoutComputableInPolyTime ProductMachine.Symbol.separator hz hn) hlt
  have hdp := MachineComposition.comp (fanoutComputableInPolyTime ProductMachine.Symbol.separator hz hd) hlt
  exact MachineComposition.comp (fanoutComputableInPolyTime ProductMachine.Symbol.separator hnp hdp)
    BooleanListMachine.andComputableInPolyTime

noncomputable def sanitizeComputableInPolyTime : TM2ComputableInPolyTime encoding encoding sanitize :=
  ConditionalMachine.branchComputableInPolyTime encoding encoding ProductMachine.Symbol.separator positiveComputableInPolyTime
    (idComputableInPolyTime encoding) (constantEncodedComputableInPolyTime encoding encoding (0,0))

noncomputable def firstProjection := productFirstTotalComputableInPolyTime finEncodingNatBool finEncodingNatBool
noncomputable def secondProjection := productSecondTotalComputableInPolyTime finEncodingNatBool finEncodingNatBool

noncomputable def firstUnary := TM2ComputableWithin.comp (TM2ComputableWithin.ofPolynomial firstProjection) UnaryNatMachine.computableWithin
noncomputable def secondUnary := TM2ComputableWithin.comp (TM2ComputableWithin.ofPolynomial secondProjection) UnaryNatMachine.computableWithin
noncomputable def unaryPair := TM2ComputableWithin.fanout ProductMachine.Symbol.separator firstUnary secondUnary
noncomputable def prepared := TM2ComputableWithin.comp (TM2ComputableWithin.ofPolynomial sanitizeComputableInPolyTime) unaryPair

def rawCodes (pair : ℕ × ℕ) : Catalogue :=
  UniformMonomialRunMachine.codes (List.replicate (sanitize pair).1 (),List.replicate (sanitize pair).2 ())

noncomputable def rawCost (pair : ℕ × ℕ) : ℕ :=
  UniformMonomialRunMachine.cost (List.replicate (sanitize pair).1 (),List.replicate (sanitize pair).2 ())+(
    UnaryNatMachine.cost (sanitize pair).1+firstProjection.time.eval (encoding.encode (sanitize pair)).length+
    (UnaryNatMachine.cost (sanitize pair).2+secondProjection.time.eval (encoding.encode (sanitize pair)).length)+
    2*(encoding.encode (sanitize pair)).length+
    2*((UnaryNatMachine.encoding.encode (List.replicate (sanitize pair).1 ())).length+
      (UnaryNatMachine.encoding.encode (List.replicate (sanitize pair).2 ())).length)+10+
    sanitizeComputableInPolyTime.time.eval (encoding.encode pair).length)

noncomputable def rawComputableWithin : TM2ComputableWithin encoding catalogueEncoding rawCodes rawCost := by
  have h := TM2ComputableWithin.comp prepared UniformMonomialRunMachine.computableWithin
  exact h

def codes (pair : ℕ × ℕ) : Catalogue := (rawCodes pair).insertionSort MonomialOrderMachine.Descending
noncomputable def cost (pair : ℕ × ℕ) : ℕ :=
  MonomialOrderMachine.sortComputableInPolyTime.time.eval (catalogueEncoding.encode (rawCodes pair)).length+rawCost pair

noncomputable def computableWithin : TM2ComputableWithin encoding catalogueEncoding codes cost :=
  TM2ComputableWithin.comp rawComputableWithin (TM2ComputableWithin.ofPolynomial MonomialOrderMachine.sortComputableInPolyTime)

theorem sanitize_le (pair : ℕ × ℕ) : (sanitize pair).1≤pair.1 ∧ (sanitize pair).2≤pair.2 := by
  unfold sanitize
  split <;> simp

theorem sanitize_length_le (pair : ℕ × ℕ) : (encoding.encode (sanitize pair)).length≤(encoding.encode pair).length := by
  simp only [encoding,ProductMachine.encoding_length]
  change (encodeNat (sanitize pair).1).length+(encodeNat (sanitize pair).2).length+1≤
    (encodeNat pair.1).length+(encodeNat pair.2).length+1
  simp only [PrefixCodec.encodeNat_length]
  have h := sanitize_le pair
  exact Nat.add_le_add_right (Nat.add_le_add (Nat.size_le_size h.1) (Nat.size_le_size h.2)) 1

theorem sanitize_values_le (n d : ℕ) : (sanitize (n,d)).1≤(n+d).choose d ∧ (sanitize (n,d)).2≤(n+d).choose d := by
  unfold sanitize
  split
  · rename_i h
    have h' : 0<n ∧ 0<d := by simpa only [positive,Bool.and_eq_true,decide_eq_true_eq] using h
    exact ⟨UniformMonomialCatalogueMachine.n_le_binomial h'.2,
      UniformMonomialCatalogueMachine.d_le_binomial h'.1⟩
  · exact ⟨Nat.zero_le _,Nat.zero_le _⟩

theorem sanitize_binomial_le (n d : ℕ) :
    ((sanitize (n,d)).1+(sanitize (n,d)).2).choose (sanitize (n,d)).2≤(n+d).choose d := by
  unfold sanitize
  split
  · exact le_rfl
  · simp only [Nat.add_zero,Nat.choose_zero_right]
    exact Nat.choose_pos (Nat.le_add_left d n)

noncomputable def rawTimePolynomial : Polynomial ℕ :=
  UniformMonomialRunMachine.timePolynomial.comp (5*Polynomial.X+1)+
    (UnaryNatMachine.timePolynomial+firstProjection.time+
      (UnaryNatMachine.timePolynomial+secondProjection.time)+
      2*Polynomial.X+8*Polynomial.X+10+sanitizeComputableInPolyTime.time)

noncomputable def timePolynomial : Polynomial ℕ :=
  MonomialOrderMachine.sortComputableInPolyTime.time.comp ((Polynomial.X+1)^4)+rawTimePolynomial

def measure (pair : ℕ × ℕ) : ℕ := (pair.1+pair.2).choose pair.2+(encoding.encode pair).length+1

theorem rawCost_le (n d : ℕ) : rawCost (n,d)≤rawTimePolynomial.eval (measure (n,d)) := by
  let s := sanitize (n,d)
  let M := (n+d).choose d
  let B := measure (n,d)
  have hv := sanitize_values_le n d
  have hm := sanitize_binomial_le n d
  have hl := sanitize_length_le (n,d)
  change (encoding.encode s).length≤(encoding.encode (n,d)).length at hl
  have henc : (encoding.encode s).length=s.1.size+s.2.size+1 := by
    simp only [encoding,ProductMachine.encoding_length,finEncodingNatBool,encodingNatBool,PrefixCodec.encodeNat_length]
  have hleft := UnaryNatMachine.cost_le s.1
  have hright := UnaryNatMachine.cost_le s.2
  have ha : s.1+s.1.size+1≤B := by dsimp [B,measure]; change s.1≤M ∧ s.2≤M at hv; change _≤_ at hl; rw [henc] at hl; omega
  have hb : s.2+s.2.size+1≤B := by dsimp [B,measure]; change s.1≤M ∧ s.2≤M at hv; change _≤_ at hl; rw [henc] at hl; omega
  have hul := hleft.trans (SerialProgram.natPolynomial_eval_monotone UnaryNatMachine.timePolynomial ha)
  have hur := hright.trans (SerialProgram.natPolynomial_eval_monotone UnaryNatMachine.timePolynomial hb)
  change UnaryNatMachine.cost s.1≤UnaryNatMachine.timePolynomial.eval B at hul
  change UnaryNatMachine.cost s.2≤UnaryNatMachine.timePolynomial.eval B at hur
  have hsource := UniformMonomialRunMachine.source_length s.1 s.2
  have hmeasure : (s.1+s.2).choose s.2+
      (UniformMonomialRunMachine.sourceEncoding.encode (List.replicate s.1 (),List.replicate s.2 ())).length≤5*B+1 := by
    rw [hsource]
    change s.1≤M ∧ s.2≤M at hv
    change (s.1+s.2).choose s.2≤M at hm
    dsimp [B,measure]
    omega
  have hr := (UniformMonomialRunMachine.cost_le s.1 s.2).trans
    (SerialProgram.natPolynomial_eval_monotone UniformMonomialRunMachine.timePolynomial hmeasure)
  change UniformMonomialRunMachine.cost (List.replicate s.1 (),List.replicate s.2 ())≤
    UniformMonomialRunMachine.timePolynomial.eval (5*B+1) at hr
  have hob : (encoding.encode (n,d)).length≤B := by dsimp [B,measure]; omega
  have hsb : (encoding.encode s).length≤B := hl.trans hob
  have hp1 := SerialProgram.natPolynomial_eval_monotone firstProjection.time hsb
  have hp2 := SerialProgram.natPolynomial_eval_monotone secondProjection.time hsb
  have hsan := SerialProgram.natPolynomial_eval_monotone sanitizeComputableInPolyTime.time hob
  change firstProjection.time.eval (encoding.encode s).length≤firstProjection.time.eval B at hp1
  change secondProjection.time.eval (encoding.encode s).length≤secondProjection.time.eval B at hp2
  change sanitizeComputableInPolyTime.time.eval (encoding.encode (n,d)).length≤sanitizeComputableInPolyTime.time.eval B at hsan
  change s.1≤M ∧ s.2≤M at hv
  have hMB : M≤B := by dsimp [B,M,measure]; omega
  change rawCost (n,d)≤rawTimePolynomial.eval B
  simp only [rawCost,UnaryNatMachine.encoding_length,List.length_replicate,rawTimePolynomial,
    Polynomial.eval_add,Polynomial.eval_comp,Polynomial.eval_mul,Polynomial.eval_ofNat,Polynomial.eval_one,Polynomial.eval_X]
  change UniformMonomialRunMachine.cost (List.replicate s.1 (),List.replicate s.2 ())+(
    UnaryNatMachine.cost s.1+firstProjection.time.eval (encoding.encode s).length+
    (UnaryNatMachine.cost s.2+secondProjection.time.eval (encoding.encode s).length)+
    2*(encoding.encode s).length+2*(2*s.1+2*s.2)+10+
    sanitizeComputableInPolyTime.time.eval (encoding.encode (n,d)).length)≤
    UniformMonomialRunMachine.timePolynomial.eval (5*B+1)+
    (UnaryNatMachine.timePolynomial.eval B+firstProjection.time.eval B+
      (UnaryNatMachine.timePolynomial.eval B+secondProjection.time.eval B)+2*B+8*B+10+
      sanitizeComputableInPolyTime.time.eval B)
  omega

theorem cost_le (n d : ℕ) : cost (n,d)≤timePolynomial.eval (measure (n,d)) := by
  let s := sanitize (n,d)
  let B := measure (n,d)
  have hv := sanitize_values_le n d
  have hm := sanitize_binomial_le n d
  have hMB : (n+d).choose d≤B := by dsimp [B,measure]; omega
  have hc := UniformMonomialCatalogueMachine.run_size_le s.1 s.2 B s.2
    (hv.1.trans hMB) (hv.2.trans hMB) (hm.trans hMB)
  have hraw : (catalogueEncoding.encode (rawCodes (n,d))).length≤(B+1)^4 := by
    simpa only [rawCodes,s,UniformMonomialRunMachine.codes_replicate] using hc
  have hs := SerialProgram.natPolynomial_eval_monotone MonomialOrderMachine.sortComputableInPolyTime.time hraw
  change MonomialOrderMachine.sortComputableInPolyTime.time.eval (catalogueEncoding.encode (rawCodes (n,d))).length≤
    MonomialOrderMachine.sortComputableInPolyTime.time.eval ((B+1)^4) at hs
  have hr := rawCost_le n d
  change cost (n,d)≤timePolynomial.eval B
  simpa only [cost,timePolynomial,Polynomial.eval_add,Polynomial.eval_comp,Polynomial.eval_pow,Polynomial.eval_one,
    Polynomial.eval_X] using Nat.add_le_add hs hr

/-- An actual ordinary-binary-input machine with a fixed polynomial bound
in binomial(n+d,d) plus the binary input length. -/
noncomputable def outputSensitiveComputable : TM2ComputableWithin encoding catalogueEncoding codes
    (fun pair => timePolynomial.eval (measure pair)) :=
  computableWithin.mono _ (by intro ⟨n,d⟩; exact cost_le n d)

end ImpDichotomy.Complexity.BinaryMonomialCatalogueMachine
