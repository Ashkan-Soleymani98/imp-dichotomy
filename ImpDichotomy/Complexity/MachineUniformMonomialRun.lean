import ImpDichotomy.Complexity.UniformMonomialCatalogueCorrectness
import ImpDichotomy.Complexity.MachinePointwiseFold
import ImpDichotomy.Complexity.MachineUnaryNat

/-! # Direct degree-round monomial enumeration

This is a genuine finite TM2 on explicit variable/degree unit lists. The
unbounded state is held on stacks, with its pointwise execution bound tied
to the binomial cardinality of distinct monomials rather than n^d tuples.
-/

namespace ImpDichotomy.Complexity.UniformMonomialRunMachine

open Turing Computability MachineComposition Algorithm MonomialMatrixMachine
open UniformMonomialCatalogueMachine UniformMonomialEnumeration

abbrev sourceEncoding := ProductMachine.encoding UnitVectorMachine.columnsEncoding UnitVectorMachine.columnsEncoding

def step (pair : Unit × State) : State := (pair.2.1,UniformMonomialCatalogueMachine.next pair.2)

noncomputable def stepComputableInPolyTime :
    TM2ComputableInPolyTime (ProductMachine.encoding (singletonEncoding Unit) stateEncoding) stateEncoding step := by
  have hs := productSecondTotalComputableInPolyTime (singletonEncoding Unit) stateEncoding
  have hc := MachineComposition.comp hs (productFirstTotalComputableInPolyTime contextEncoding catalogueEncoding)
  have hn := MachineComposition.comp hs UniformMonomialCatalogueMachine.nextComputableInPolyTime
  exact fanoutComputableInPolyTime ProductMachine.Symbol.separator hc hn

theorem fold_run (xs : List Unit) (ctx : Context) (k : ℕ) :
    FoldMachine.fold step xs (ctx,run ctx.2.1 ctx.2.2 k)=(ctx,run ctx.2.1 ctx.2.2 (k+xs.length)) := by
  induction xs generalizing k with
  | nil => simp only [FoldMachine.fold_nil,List.length_nil,Nat.add_zero]
  | cons a xs ih =>
    rw [FoldMachine.fold_cons]
    change FoldMachine.fold step xs (ctx,run ctx.2.1 ctx.2.2 (k+1))=_
    rw [ih]
    simp only [List.length_cons]
    congr 2
    omega

def setup (input : List Unit × List Unit) : List Unit × State :=
  (input.2,((input.1,(UnitVectorMachine.indices input.1,input.2.length)),[[]]))

noncomputable def setupComputableInPolyTime :
    TM2ComputableInPolyTime sourceEncoding (FoldMachine.inputEncoding (singletonEncoding Unit) stateEncoding) setup := by
  have hn := productFirstTotalComputableInPolyTime UnitVectorMachine.columnsEncoding UnitVectorMachine.columnsEncoding
  have hd := productSecondTotalComputableInPolyTime UnitVectorMachine.columnsEncoding UnitVectorMachine.columnsEncoding
  have ha := MachineComposition.comp hn UnitVectorMachine.indicesComputableInPolyTime
  have hl := MachineComposition.comp hd (ListLengthMachine.computableInPolyTime (singletonEncoding Unit))
  have hc := fanoutComputableInPolyTime ProductMachine.Symbol.separator hn
    (fanoutComputableInPolyTime ProductMachine.Symbol.separator ha hl)
  have hi := fanoutComputableInPolyTime ProductMachine.Symbol.separator hc
    (constantEncodedComputableInPolyTime sourceEncoding catalogueEncoding [[]])
  exact fanoutComputableInPolyTime ProductMachine.Symbol.separator hd hi

def codes (input : List Unit × List Unit) : Catalogue :=
  (FoldMachine.fold step (setup input).1 (setup input).2).2

noncomputable def body := FoldMachine.pointwiseComputable (singletonEncoding Unit) stateEncoding step
  stepComputableInPolyTime ProductMachine.Symbol.separator
  (FoldMachine.dataPrefixWidth stateEncoding step)
  (FoldMachine.dataPrefixWidth_bound stateEncoding step)

noncomputable def projection := productSecondTotalComputableInPolyTime contextEncoding catalogueEncoding

noncomputable def cost (input : List Unit × List Unit) : ℕ :=
  projection.time.eval (stateEncoding.encode (FoldMachine.fold step (setup input).1 (setup input).2)).length+
  (FoldMachine.pointwiseCost (singletonEncoding Unit) stateEncoding step stepComputableInPolyTime
    (FoldMachine.dataPrefixWidth stateEncoding step) (setup input)+
    setupComputableInPolyTime.time.eval (sourceEncoding.encode input).length)

noncomputable def computableWithin : TM2ComputableWithin sourceEncoding catalogueEncoding codes cost := by
  have h := TM2ComputableWithin.comp
    (TM2ComputableWithin.comp (TM2ComputableWithin.ofPolynomial setupComputableInPolyTime) body)
    (TM2ComputableWithin.ofPolynomial projection)
  change TM2ComputableWithin sourceEncoding catalogueEncoding
    (fun input => (FoldMachine.fold step (setup input).1 (setup input).2).2) cost
  exact h

theorem codes_replicate (n d : ℕ) : codes (List.replicate n (),List.replicate d ())=run (List.range n) d d := by
  rw [codes,setup,UnitVectorMachine.indices_replicate,List.map_coe_finRange,List.length_replicate]
  have h := fold_run (List.replicate d ()) (List.replicate n (),(List.range n,d)) 0
  simpa only [List.length_replicate,Nat.zero_add,run] using congrArg Prod.snd h

theorem source_length (n d : ℕ) : (sourceEncoding.encode (List.replicate n (),List.replicate d ())).length=2*n+2*d+1 := by
  rw [sourceEncoding,ProductMachine.encoding_length]
  change (UnaryNatMachine.encoding.encode (List.replicate n ())).length+
    (UnaryNatMachine.encoding.encode (List.replicate d ())).length+1=_
  rw [UnaryNatMachine.encoding_length,UnaryNatMachine.encoding_length,List.length_replicate,List.length_replicate]

noncomputable def setupLengthPolynomial : Polynomial ℕ :=
  Polynomial.X+Polynomial.C (pushBound setupComputableInPolyTime.tm)*setupComputableInPolyTime.time

theorem setup_length_le (input : List Unit × List Unit) :
    ((FoldMachine.inputEncoding (singletonEncoding Unit) stateEncoding).encode (setup input)).length≤
      setupLengthPolynomial.eval (sourceEncoding.encode input).length := by
  have h := outputsInTime_length setupComputableInPolyTime.tm _ _ _ (setupComputableInPolyTime.outputsFun input)
  simpa only [List.length_map,setupLengthPolynomial,Polynomial.eval_add,Polynomial.eval_mul,
    Polynomial.eval_C,Polynomial.eval_X,Nat.mul_comm] using h

noncomputable def retainedBound : Polynomial ℕ := setupLengthPolynomial+(Polynomial.X+1)^4+1
noncomputable def widthBound : Polynomial ℕ := (Polynomial.X+1)*retainedBound
noncomputable def totalBound : Polynomial ℕ := setupLengthPolynomial+widthBound+retainedBound
noncomputable def timePolynomial : Polynomial ℕ :=
  projection.time.comp totalBound+
  ((FoldMachine.pointwiseTimePolynomial (singletonEncoding Unit) stateEncoding step stepComputableInPolyTime).comp totalBound+
    setupComputableInPolyTime.time)

theorem retained_prefix_bound (n d k : ℕ) (hk : k≤d) :
    (stateEncoding.encode (FoldMachine.fold step (List.replicate k ())
      (setup (List.replicate n (),List.replicate d ())).2)).length≤
    retainedBound.eval ((n+d).choose d+(sourceEncoding.encode (List.replicate n (),List.replicate d ())).length) := by
  let input := (List.replicate n (),List.replicate d ())
  let B := (n+d).choose d+(sourceEncoding.encode input).length
  have hs := setup_length_le input
  have hsmono := SerialProgram.natPolynomial_eval_monotone setupLengthPolynomial (Nat.le_add_left (sourceEncoding.encode input).length ((n+d).choose d))
  change setupLengthPolynomial.eval (sourceEncoding.encode input).length≤setupLengthPolynomial.eval B at hsmono
  have hc : (contextEncoding.encode (setup input).2.1).length≤setupLengthPolynomial.eval B := by
    have hctx : (contextEncoding.encode (setup input).2.1).length≤(stateEncoding.encode (setup input).2).length := by
      rw [stateEncoding,ProductMachine.encoding_length]
      omega
    have hstate : (stateEncoding.encode (setup input).2).length≤
        ((FoldMachine.inputEncoding (singletonEncoding Unit) stateEncoding).encode (setup input)).length := by
      rw [FoldMachine.inputEncoding,ProductMachine.encoding_length]
      omega
    exact (hctx.trans (hstate.trans hs)).trans hsmono
  have hc' : (contextEncoding.encode (List.replicate n (),(List.range n,d))).length≤setupLengthPolynomial.eval B := by
    simpa only [input,setup,UnitVectorMachine.indices_replicate,List.map_coe_finRange,List.length_replicate] using hc
  have hn : n≤B := by dsimp [B,input]; rw [source_length]; omega
  have hd : d≤B := by dsimp [B,input]; rw [source_length]; omega
  have hcat := run_size_le n d B k hn (hk.trans hd) (by dsimp [B]; omega)
  rw [setup,UnitVectorMachine.indices_replicate,List.map_coe_finRange,List.length_replicate]
  have hf := fold_run (List.replicate k ()) (List.replicate n (),(List.range n,d)) 0
  simp only [List.length_replicate,Nat.zero_add,run] at hf
  rw [hf,stateEncoding,ProductMachine.encoding_length]
  change (contextEncoding.encode (List.replicate n (),(List.range n,d))).length+(catalogueEncoding.encode (run (List.range n) d k)).length+1≤_
  simp only [retainedBound,Polynomial.eval_add,Polynomial.eval_pow,Polynomial.eval_one,Polynomial.eval_X]
  change _≤setupLengthPolynomial.eval B+(B+1)^4+1
  omega

theorem cost_le (n d : ℕ) : cost (List.replicate n (),List.replicate d ())≤
    timePolynomial.eval ((n+d).choose d+(sourceEncoding.encode (List.replicate n (),List.replicate d ())).length) := by
  let input := (List.replicate n (),List.replicate d ())
  let B := (n+d).choose d+(sourceEncoding.encode input).length
  have hs := setup_length_le input
  have hsmono := SerialProgram.natPolynomial_eval_monotone setupLengthPolynomial
    (Nat.le_add_left (sourceEncoding.encode input).length ((n+d).choose d))
  change setupLengthPolynomial.eval (sourceEncoding.encode input).length≤setupLengthPolynomial.eval B at hsmono
  have hr : retainedBound.eval B≤totalBound.eval B := by
    simp only [totalBound,Polynomial.eval_add]; omega
  have hq : setupLengthPolynomial.eval B≤totalBound.eval B := by
    simp only [totalBound,Polynomial.eval_add]; omega
  have hw : widthBound.eval B≤totalBound.eval B := by
    simp only [totalBound,Polynomial.eval_add]; omega
  have hd : d≤B := by dsimp [B,input]; rw [source_length]; omega
  have hsize : FoldMachine.dataPrefixWidth stateEncoding step (setup input)≤widthBound.eval B := by
    have h := FoldMachine.dataPrefixWidth_le stateEncoding step (setup input)
      (retainedBound.eval B) (by
        intro k _
        change (stateEncoding.encode (FoldMachine.fold step ((List.replicate d ()).take k) (setup input).2)).length≤_
        rw [List.take_replicate]
        exact retained_prefix_bound n d (min k d) (min_le_right _ _))
    simp only [setup,input,List.length_replicate] at h
    have h' := h.trans (Nat.mul_le_mul_right (retainedBound.eval B) (Nat.add_le_add_right hd 1))
    simpa only [widthBound,Polynomial.eval_mul,Polynomial.eval_add,Polynomial.eval_X,Polynomial.eval_one,
      setup,input,List.length_replicate] using h'
  have hbody := FoldMachine.pointwiseCost_le (singletonEncoding Unit) stateEncoding step stepComputableInPolyTime
    (FoldMachine.dataPrefixWidth stateEncoding step) (setup input) (totalBound.eval B)
    ((hs.trans hsmono).trans hq) (hsize.trans hw)
  have hfinal : (stateEncoding.encode (FoldMachine.fold step (setup input).1 (setup input).2)).length≤totalBound.eval B :=
    (retained_prefix_bound n d d le_rfl).trans hr
  have hp := SerialProgram.natPolynomial_eval_monotone projection.time hfinal
  change projection.time.eval (stateEncoding.encode (FoldMachine.fold step (setup input).1 (setup input).2)).length≤
    projection.time.eval (totalBound.eval B) at hp
  have ht := SerialProgram.natPolynomial_eval_monotone setupComputableInPolyTime.time
    (Nat.le_add_left (sourceEncoding.encode input).length ((n+d).choose d))
  change setupComputableInPolyTime.time.eval (sourceEncoding.encode input).length≤setupComputableInPolyTime.time.eval B at ht
  change cost input≤timePolynomial.eval B
  simpa only [cost,timePolynomial,Polynomial.eval_add,Polynomial.eval_comp] using Nat.add_le_add hp (Nat.add_le_add hbody ht)

end ImpDichotomy.Complexity.UniformMonomialRunMachine
