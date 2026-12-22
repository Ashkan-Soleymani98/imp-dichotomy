import ImpDichotomy.Complexity.MachinePointwiseTime

/-! # Polynomial closure for genuine measured execution bounds

All inputs and outputs still use the same FinTM2 machines and strict halt
configurations. The measure may include an output-size parameter. These
lemmas only propagate already checked literal execution bounds.
-/

namespace ImpDichotomy.Complexity.TM2ComputableWithin

open Turing Computability MachineComposition

variable {A B C : Type} {ea : FinEncoding A} {eb : FinEncoding B} {ec : FinEncoding C}
variable {f : A → B} {g : B → C}

noncomputable def ofPolynomialMeasured (h : TM2ComputableInPolyTime ea eb f) (measure : A → ℕ)
    (hin : ∀a,(ea.encode a).length ≤ measure a) :
    TM2ComputableWithin ea eb f (fun a => h.time.eval (measure a)) :=
  (ofPolynomial h).mono _ (fun a => SerialProgram.natPolynomial_eval_monotone h.time (hin a))

noncomputable def prePolynomial (h : TM2ComputableInPolyTime ea eb f)
    {measure : B → ℕ} {p : Polynomial ℕ}
    (hg : TM2ComputableWithin eb ec g (fun b => p.eval (measure b)))
    (sourceMeasure : A → ℕ) (hin : ∀a,(ea.encode a).length≤sourceMeasure a)
    (hmeasure : ∀a,measure (f a)≤sourceMeasure a) :
    TM2ComputableWithin ea ec (g ∘ f) (fun a => (p+h.time).eval (sourceMeasure a)) := by
  have hc := comp (ofPolynomial h) hg
  apply hc.mono
  intro a
  simpa only [Polynomial.eval_add] using Nat.add_le_add
    (SerialProgram.natPolynomial_eval_monotone p (hmeasure a))
    (SerialProgram.natPolynomial_eval_monotone h.time (hin a))

noncomputable def postPolynomial {measure : A → ℕ} {p : Polynomial ℕ}
    (hf : TM2ComputableWithin ea eb f (fun a => p.eval (measure a)))
    (hin : ∀a,(ea.encode a).length ≤ measure a) (hg : TM2ComputableInPolyTime eb ec g) :
    TM2ComputableWithin ea ec (g ∘ f)
      (fun a => (hg.time.comp (Polynomial.X+Polynomial.C (pushBound hf.tm)*p)+p).eval (measure a)) := by
  have hc := comp hf (ofPolynomial hg)
  apply hc.mono
  intro a
  have hl := outputsInTime_length hf.tm _ _ _ (hf.outputsFun a)
  simp only [List.length_map] at hl
  have hb : (eb.encode (f a)).length ≤ measure a+pushBound hf.tm*p.eval (measure a) := by
    nlinarith [hin a]
  have ht := SerialProgram.natPolynomial_eval_monotone hg.time hb
  change hg.time.eval (eb.encode (f a)).length≤hg.time.eval (measure a+pushBound hf.tm*p.eval (measure a)) at ht
  simpa only [Polynomial.eval_add,Polynomial.eval_comp,Polynomial.eval_mul,Polynomial.eval_C,Polynomial.eval_X]
    using Nat.add_le_add_right ht (p.eval (measure a))

noncomputable def fanoutMeasured {g : A → C} {measure : A → ℕ} {p q : Polynomial ℕ}
    (default : ea.Γ) (hf : TM2ComputableWithin ea eb f (fun a => p.eval (measure a)))
    (hg : TM2ComputableWithin ea ec g (fun a => q.eval (measure a)))
    (hin : ∀a,(ea.encode a).length ≤ measure a) :
    TM2ComputableWithin ea (ProductMachine.encoding eb ec) (fun a => (f a,g a))
      (fun a => (6*Polynomial.X+Polynomial.C (1+2*pushBound hf.tm)*p+
        Polynomial.C (1+2*pushBound hg.tm)*q+10).eval (measure a)) := by
  have hc := fanout default hf hg
  apply hc.mono
  intro a
  have hfout := outputsInTime_length hf.tm _ _ _ (hf.outputsFun a)
  have hgout := outputsInTime_length hg.tm _ _ _ (hg.outputsFun a)
  simp only [List.length_map] at hfout hgout
  simp only [Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_C,Polynomial.eval_ofNat,Polynomial.eval_X]
  nlinarith [hin a]

end ImpDichotomy.Complexity.TM2ComputableWithin
