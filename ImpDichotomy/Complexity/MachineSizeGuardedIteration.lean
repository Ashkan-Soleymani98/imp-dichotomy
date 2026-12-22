import ImpDichotomy.Complexity.MachineEncodingSize
import ImpDichotomy.Complexity.MachineFold
import ImpDichotomy.Complexity.MachineConditional

/-! # Actual iteration with an encoded-size guard

Every iteration runs the supplied genuine machine and measures its actual
output word. The retained context and a fixed polynomial size guard bound
every intermediate stack word, including arbitrary malformed raw data.
Correctness applications separately prove that the guard never rejects.
-/

namespace ImpDichotomy.Complexity.SizeGuardedIterationMachine

open Turing Computability MachineComposition

variable {C V : Type}

def stateEncoding (ec : FinEncoding C) (ev : FinEncoding V) := ProductMachine.encoding ec ev

def step (ec : FinEncoding C) (ev : FinEncoding V) (p : Polynomial ℕ)
    (next : C × V → V) (fallback : V) (pair : Unit × (C × V)) : C × V :=
  let candidate:=next pair.2
  (pair.2.1,if (ev.encode candidate).length≤p.eval (ec.encode pair.2.1).length then candidate else fallback)

noncomputable def stepComputableInPolyTime (ec : FinEncoding C) (ev : FinEncoding V)
    (p : Polynomial ℕ) (next : C × V → V) (fallback : V)
    (hnext : TM2ComputableInPolyTime (stateEncoding ec ev) ev next) :
    TM2ComputableInPolyTime (ProductMachine.encoding (singletonEncoding Unit) (stateEncoding ec ev))
      (stateEncoding ec ev) (step ec ev p next fallback) := by
  let ei := ProductMachine.encoding (singletonEncoding Unit) (stateEncoding ec ev)
  have hs := productSecondTotalComputableInPolyTime (singletonEncoding Unit) (stateEncoding ec ev)
  have hc := MachineComposition.comp hs (productFirstTotalComputableInPolyTime ec ev)
  have hn := MachineComposition.comp hs hnext
  have hsize := MachineComposition.comp hn (encodingSizeComputableInPolyTime ev)
  have hctx := MachineComposition.comp hc (encodingSizeComputableInPolyTime ec)
  have hb := MachineComposition.comp hctx (PolynomialBoundMachine.evalComputableInPolyTime p)
  have ht := MachineComposition.comp (fanoutComputableInPolyTime ProductMachine.Symbol.separator hsize hb)
    TermValidationMachine.natLessEqualComputableInPolyTime
  have hv := ConditionalMachine.branchComputableInPolyTime ei ev ProductMachine.Symbol.separator ht hn
    (constantEncodedComputableInPolyTime ei ev fallback)
  have h := fanoutComputableInPolyTime ProductMachine.Symbol.separator hc hv
  simpa only [Function.comp_def,step,decide_eq_true_eq,ei] using h

theorem fold_context (ec : FinEncoding C) (ev : FinEncoding V) (p : Polynomial ℕ)
    (next : C × V → V) (fallback : V) (xs : List Unit) (initial : C × V) :
    (FoldMachine.fold (step ec ev p next fallback) xs initial).1=initial.1 := by
  induction xs generalizing initial with
  | nil => rfl
  | cons a xs ih => rw [FoldMachine.fold_cons,ih]; rfl

theorem fold_size_max (ec : FinEncoding C) (ev : FinEncoding V) (p : Polynomial ℕ)
    (next : C × V → V) (fallback : V) (xs : List Unit) (initial : C × V) :
    (ev.encode (FoldMachine.fold (step ec ev p next fallback) xs initial).2).length ≤
      max (ev.encode initial.2).length ((ev.encode fallback).length+p.eval (ec.encode initial.1).length) := by
  induction xs generalizing initial with
  | nil => exact Nat.le_max_left _ _
  | cons a xs ih =>
    rw [FoldMachine.fold_cons]
    have h := ih (step ec ev p next fallback (a,initial))
    have hs : (ev.encode (step ec ev p next fallback (a,initial)).2).length ≤
        (ev.encode fallback).length+p.eval (ec.encode initial.1).length := by
      dsimp only [step]
      split <;> omega
    exact h.trans (max_le (hs.trans (Nat.le_max_right _ _)) (Nat.le_max_right _ _))

theorem fold_size (ec : FinEncoding C) (ev : FinEncoding V) (p : Polynomial ℕ)
    (next : C × V → V) (fallback : V) (xs : List Unit) (initial : C × V) :
    (ev.encode (FoldMachine.fold (step ec ev p next fallback) xs initial).2).length ≤
      (ev.encode initial.2).length+(ev.encode fallback).length+p.eval (ec.encode initial.1).length := by
  have h := fold_size_max ec ev p next fallback xs initial
  omega

theorem prefixSizeBound (ec : FinEncoding C) (ev : FinEncoding V) (p : Polynomial ℕ)
    (next : C × V → V) (fallback : V) :
    FoldMachine.PrefixSizeBound (singletonEncoding Unit) (stateEncoding ec ev)
      (step ec ev p next fallback) (2*Polynomial.X+p+Polynomial.C ((ev.encode fallback).length+2)) := by
  intro xs initial before after _
  let N:=((FoldMachine.inputEncoding (singletonEncoding Unit) (stateEncoding ec ev)).encode (xs,initial)).length
  have hN : N=(FoldMachine.encodeList (singletonEncoding Unit) xs).length+
      ((ec.encode initial.1).length+(ev.encode initial.2).length+1)+1 := by
    simp only [N,FoldMachine.inputEncoding,stateEncoding,ProductMachine.encoding_length,FoldMachine.listEncoding]
  have hc : (ec.encode initial.1).length≤N := by omega
  have hv : (ev.encode initial.2).length≤N := by omega
  have hp := SerialProgram.natPolynomial_eval_monotone p hc
  change p.eval (ec.encode initial.1).length≤p.eval N at hp
  have hf := fold_size ec ev p next fallback before initial
  rw [stateEncoding,ProductMachine.encoding_length,fold_context]
  simp only [Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_ofNat,Polynomial.eval_X,Polynomial.eval_C]
  change (ec.encode initial.1).length+_+1 ≤ 2*N+p.eval N+((ev.encode fallback).length+2)
  omega

noncomputable def computableInPolyTime (ec : FinEncoding C) (ev : FinEncoding V)
    (p : Polynomial ℕ) (next : C × V → V) (fallback : V)
    (hnext : TM2ComputableInPolyTime (stateEncoding ec ev) ev next) :
    TM2ComputableInPolyTime (FoldMachine.inputEncoding (singletonEncoding Unit) (stateEncoding ec ev))
      (stateEncoding ec ev) (fun pair => FoldMachine.fold (step ec ev p next fallback) pair.1 pair.2) :=
  foldComputableInPolyTime (singletonEncoding Unit) (stateEncoding ec ev) (step ec ev p next fallback)
    (stepComputableInPolyTime ec ev p next fallback hnext)
    (2*Polynomial.X+p+Polynomial.C ((ev.encode fallback).length+2))
    (prefixSizeBound ec ev p next fallback)

end ImpDichotomy.Complexity.SizeGuardedIterationMachine
