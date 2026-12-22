import ImpDichotomy.Complexity.MachinePointwiseFold
import ImpDichotomy.Complexity.MachineConditional
import ImpDichotomy.Complexity.MachineEncodingSize
import ImpDichotomy.Complexity.BinaryLongDivision

/-! # Actual binary-to-unary output with a pointwise value bound

Each most-significant-first bit doubles the stack-held unary output and
appends at most one unit. The input number is never in finite control.
This machine is deliberately not claimed polynomial in binary input size.
-/

namespace ImpDichotomy.Complexity.UnaryNatMachine

open Turing Computability MachineComposition

abbrev encoding := FoldMachine.listEncoding (singletonEncoding Unit)
abbrev bitListEncoding := FoldMachine.listEncoding (singletonEncoding Bool)

def step (pair : Bool × List Unit) : List Unit :=
  pair.2++pair.2++(if pair.1 then [()] else [])

noncomputable def stepComputableInPolyTime :
    TM2ComputableInPolyTime (ProductMachine.encoding (singletonEncoding Bool) encoding) encoding step := by
  have hb := productFirstTotalComputableInPolyTime (singletonEncoding Bool) encoding
  have hx := productSecondTotalComputableInPolyTime (singletonEncoding Bool) encoding
  have hdouble := MachineComposition.comp (fanoutComputableInPolyTime ProductMachine.Symbol.separator hx hx)
    (FoldMachine.appendComputableInPolyTime (singletonEncoding Unit))
  have hbool : TM2ComputableInPolyTime (singletonEncoding Bool) finEncodingBoolBool id :=
    encodedMapComputableInPolyTime _ _ _ id false (fun _ => rfl)
  have hbit := MachineComposition.comp hb hbool
  have hlast := ConditionalMachine.branchComputableInPolyTime _ encoding ProductMachine.Symbol.separator hbit
    (constantEncodedComputableInPolyTime _ encoding [()]) (constantEncodedComputableInPolyTime _ encoding [])
  exact MachineComposition.comp (fanoutComputableInPolyTime ProductMachine.Symbol.separator hdouble hlast)
    (FoldMachine.appendComputableInPolyTime (singletonEncoding Unit))

theorem step_length (bit : Bool) (xs : List Unit) :
    (step (bit,xs)).length=NatDivisionMachine.horner xs.length bit := by
  cases bit <;> simp [step,NatDivisionMachine.horner,NatDivisionMachine.bitValue] <;> omega

theorem fold_length (bits : Bits) (xs : List Unit) :
    (FoldMachine.fold step bits xs).length=bits.foldl NatDivisionMachine.horner xs.length := by
  induction bits generalizing xs with
  | nil => rfl
  | cons b bits ih => rw [FoldMachine.fold_cons,ih,List.foldl_cons,step_length]

theorem fold_length_mono (bits : Bits) (xs : List Unit) : xs.length≤(FoldMachine.fold step bits xs).length := by
  induction bits generalizing xs with
  | nil => exact le_rfl
  | cons b bits ih =>
    have h := ih (step (b,xs))
    rw [FoldMachine.fold_cons]
    rw [step_length] at h
    cases b <;> simp only [NatDivisionMachine.horner,NatDivisionMachine.bitValue,
      Bool.false_eq_true,if_false,if_true] at h <;> omega

theorem encoding_length (xs : List Unit) : (encoding.encode xs).length=2*xs.length := by
  change (FoldMachine.encodeList (singletonEncoding Unit) xs).length=_
  rw [CertificateListMachine.encodeList_singleton,CertificateListMachine.recode_length]

def width (pair : Bits × List Unit) : ℕ := 2*(FoldMachine.fold step pair.1 pair.2).length

theorem prefix_size (bits : Bits) (xs : List Unit) (before after : Bits) (h : bits=before++after) :
    (encoding.encode (FoldMachine.fold step before xs)).length≤width (bits,xs) := by
  rw [encoding_length]
  unfold width
  rw [h,FoldMachine.fold_append]
  exact Nat.mul_le_mul_left 2 (fold_length_mono after _)

def setup (n : ℕ) : Bits × List Unit := ((encodeNat n).reverse,[])

noncomputable def setupComputableInPolyTime :
    TM2ComputableInPolyTime finEncodingNatBool (FoldMachine.inputEncoding (singletonEncoding Bool) encoding) setup := by
  have hw : TM2ComputableInPolyTime finEncodingNatBool bitsEncoding encodeNat := encodingWordComputableInPolyTime _
  have hr := MachineComposition.comp hw (ReverseWordMachine.computableInPolyTime false)
  have hbits := MachineComposition.comp hr (CertificateListMachine.computableInPolyTime (D := Bool))
  have h := fanoutComputableInPolyTime false hbits (constantEncodedComputableInPolyTime finEncodingNatBool encoding [])
  exact h

theorem fold_setup (n : ℕ) : FoldMachine.fold step (setup n).1 (setup n).2=List.replicate n () := by
  apply List.eq_replicate_iff.mpr
  refine ⟨?_,by intro a _; exact Subsingleton.elim _ _⟩
  rw [fold_length]
  exact NatDivisionMachine.read_encodeNat n

noncomputable def body := FoldMachine.pointwiseComputable (singletonEncoding Bool) encoding step
  stepComputableInPolyTime .separator width prefix_size

noncomputable def cost (n : ℕ) : ℕ :=
  FoldMachine.pointwiseCost (singletonEncoding Bool) encoding step stepComputableInPolyTime width (setup n)+
    setupComputableInPolyTime.time.eval (finEncodingNatBool.encode n).length

noncomputable def computableWithin :
    TM2ComputableWithin finEncodingNatBool encoding (fun n => List.replicate n ()) cost := by
  have h := TM2ComputableWithin.comp (TM2ComputableWithin.ofPolynomial setupComputableInPolyTime) body
  simpa only [Function.comp_def,fold_setup,cost] using h

noncomputable def timePolynomial : Polynomial ℕ :=
  (FoldMachine.pointwiseTimePolynomial (singletonEncoding Bool) encoding step stepComputableInPolyTime).comp
    (2*Polynomial.X)+setupComputableInPolyTime.time

theorem cost_le (n : ℕ) : cost n≤timePolynomial.eval (n+n.size+1) := by
  have hi : ((FoldMachine.inputEncoding (singletonEncoding Bool) encoding).encode (setup n)).length=2*n.size+1 := by
    rw [FoldMachine.inputEncoding,ProductMachine.encoding_length]
    change (FoldMachine.encodeList (singletonEncoding Bool) (encodeNat n).reverse).length+0+1=_
    rw [CertificateListMachine.encodeList_singleton,CertificateListMachine.recode_length,List.length_reverse,
      PrefixCodec.encodeNat_length]
  have hw : width (setup n)=2*n := by rw [width,fold_setup,List.length_replicate]
  have hb := FoldMachine.pointwiseCost_le (singletonEncoding Bool) encoding step stepComputableInPolyTime width
    (setup n) (2*(n+n.size+1)) (by rw [hi]; omega) (by rw [hw]; omega)
  have hs := SerialProgram.natPolynomial_eval_monotone setupComputableInPolyTime.time
    (by simp only [finEncodingNatBool,encodingNatBool,PrefixCodec.encodeNat_length]; omega :
      (finEncodingNatBool.encode n).length≤n+n.size+1)
  change setupComputableInPolyTime.time.eval (finEncodingNatBool.encode n).length≤
    setupComputableInPolyTime.time.eval (n+n.size+1) at hs
  simpa only [cost,timePolynomial,Polynomial.eval_add,Polynomial.eval_comp,Polynomial.eval_mul,
    Polynomial.eval_ofNat,Polynomial.eval_X] using Nat.add_le_add hb hs

end ImpDichotomy.Complexity.UnaryNatMachine
