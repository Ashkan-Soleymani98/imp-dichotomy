import ImpDichotomy.Complexity.HomogeneousCircuitArrayBounds

/-! # An unconditional polynomial-time shared-circuit vector evaluator

Every source array and every gate list has a genuine finite TM2 execution
certificate. Prefix states have cubic encoded size in the complete source
word: row counts and widths are bounded by source delimiters, while one
shared denominator gives additive coefficient bit growth. This applies to
malformed references and ragged arrays too; no validity or runtime oracle is
required by the program certificate.
-/

namespace ImpDichotomy.Complexity.HomogeneousCircuitMachine

open Turing Computability MachineComposition

def encoding : FinEncoding (List Gate × List Row) := FoldMachine.inputEncoding gateEncoding rowsEncoding

theorem gateCost_le_encode (g : Gate) : gateCost g≤(gateEncoding.encode g).length := by
  have hc:=coefficientCost_le_encode g.2.1
  change coefficientCost g.2.1≤(RawFractionMachine.encoding.encode g.2.1).length at hc
  simp only [gateEncoding,payloadEncoding,indicesEncoding,ProductMachine.encoding_length]
  unfold gateCost
  split <;> omega

theorem gatesBudget_le_encoding (gates : List Gate) :
    gatesBudget gates≤(FoldMachine.encodeList gateEncoding gates).length := by
  induction gates with
  | nil => rfl
  | cons g gates ih =>
    have hg:=gateCost_le_encode g
    simp only [gatesBudget,List.map_cons,List.sum_cons,FoldMachine.encodeList_cons,List.length_append,List.length_map,List.length_cons] at *
    omega

theorem gatesBudget_append (a b : List Gate) : gatesBudget (a++b)=gatesBudget a+gatesBudget b := by
  simp only [gatesBudget,List.map_append,List.sum_append]

noncomputable def stateSizeBound : Polynomial ℕ := 20*(Polynomial.X+1)^3

theorem prefixSizeBound : FoldMachine.PrefixSizeBound gateEncoding rowsEncoding step stateSizeBound := by
  intro gates original before after heq
  subst gates
  let G:=(FoldMachine.encodeList gateEncoding (before++after)).length
  let R:=(rowsEncoding.encode original).length
  let N:=G+R+1
  have hN : ((FoldMachine.inputEncoding gateEncoding rowsEncoding).encode (before++after,original)).length=N := by
    exact ProductMachine.encoding_length _ _ _
  have hbefore : (FoldMachine.encodeList gateEncoding before).length≤G := by
    dsimp only [G]
    rw [FoldMachine.encodeList_append,List.length_append]
    omega
  have hbcount : before.length≤G := (FoldMachine.length_le_encodeList_length gateEncoding before).trans hbefore
  have hrcount : original.length≤R := FoldMachine.length_le_encodeList_length rowEncoding original
  have hcost : coefficientBudget original.flatten+gatesBudget before≤N := by
    have hr:=coefficientBudget_le_rowsEncoding original
    have hg:=(gatesBudget_le_encoding before).trans hbefore
    dsimp only [R,N] at *
    omega
  have hw : WidthBound original R := by
    intro row hr
    exact (FoldMachine.length_le_encodeList_length RawFractionMachine.encoding row).trans
      (FoldMachine.item_length_le_encodeList_length rowEncoding original row hr)
  have hs:=run_encoded_length_le before original R hw
  have hcounts : original.length+before.length≤N := by dsimp only [N]; omega
  have hR : R≤N := by dsimp only [N]; omega
  have hinner : R+2*(coefficientBudget original.flatten+gatesBudget before)+5≤3*N+5 := by omega
  have hbracket : R*(R+2*(coefficientBudget original.flatten+gatesBudget before)+5)+1≤N*(3*N+5)+1 :=
    Nat.add_le_add_right (Nat.mul_le_mul hR hinner) 1
  have hproduct:=Nat.mul_le_mul hcounts hbracket
  change (rowsEncoding.encode (run before original)).length≤_
  apply hs.trans (hproduct.trans ?_)
  rw [hN]
  simp only [stateSizeBound,Polynomial.eval_mul,Polynomial.eval_ofNat,Polynomial.eval_pow,
    Polynomial.eval_add,Polynomial.eval_X,Polynomial.eval_one]
  nlinarith

noncomputable def computableInPolyTime :
    TM2ComputableInPolyTime encoding rowsEncoding (fun pair => run pair.1 pair.2) :=
  foldComputableInPolyTime gateEncoding rowsEncoding step stepComputableInPolyTime stateSizeBound prefixSizeBound

/-- Retain exactly the requested output vector after executing every gate. -/
def output (pair : (List Gate × List Row) × ℕ) : Row := lookupRow (run pair.1.1 pair.1.2,pair.2)

def outputEncoding : FinEncoding ((List Gate × List Row) × ℕ) := ProductMachine.encoding encoding finEncodingNatBool

noncomputable def outputComputableInPolyTime :
    TM2ComputableInPolyTime outputEncoding rowEncoding output := by
  have hsource:=productFirstTotalComputableInPolyTime encoding finEncodingNatBool
  have hi:=productSecondTotalComputableInPolyTime encoding finEncodingNatBool
  have hr:=MachineComposition.comp hsource computableInPolyTime
  simpa only [Function.comp_def,output] using MachineComposition.comp
    (fanoutComputableInPolyTime ProductMachine.Symbol.separator hr hi) lookupRowComputableInPolyTime

theorem output_encodeCircuit {m n w : ℕ} (C : Reduction.Homogeneous.Circuit (Fin m) n)
    (input : Fin m → Fin w → ℚ) (ref : Fin m ⊕ Fin n) :
    output ((encodeCircuit C,canonicalRows input),reference ref)=
      RationalRowMachine.canonicalRow (C.output ref input) := by
  rw [output,run_encodeCircuit,lookup_reference]
  rfl

end ImpDichotomy.Complexity.HomogeneousCircuitMachine
