import ImpDichotomy.Complexity.MachineFanout

/-! # Pointwise time bounds for the same actual finite TM2 model

Output-sensitive algorithms may have exponentially many output symbols in
the binary parameter length. This certificate bounds the literal execution
on each encoded input. It does not change P, NP, or the polynomial-time
definition. The polynomial specialization below returns their existing
Mathlib certificate.
-/

namespace ImpDichotomy.Complexity

open Turing Computability MachineComposition

structure TM2ComputableWithin {A B : Type} (ea : FinEncoding A) (eb : FinEncoding B)
    (f : A → B) (cost : A → ℕ) extends TM2ComputableAux ea.Γ eb.Γ where
  outputsFun : ∀a,TM2OutputsInTime tm ((ea.encode a).map inputAlphabet.symm)
    (some ((eb.encode (f a)).map outputAlphabet.symm)) (cost a)

namespace TM2ComputableWithin

variable {A B C : Type} {ea : FinEncoding A} {eb : FinEncoding B} {ec : FinEncoding C}
variable {f : A → B} {g : B → C} {cost : A → ℕ}

noncomputable def ofPolynomial (h : TM2ComputableInPolyTime ea eb f) :
    TM2ComputableWithin ea eb f (fun a => h.time.eval (ea.encode a).length) :=
  ⟨h.toTM2ComputableAux,h.outputsFun⟩

def mono (h : TM2ComputableWithin ea eb f cost) (newCost : A → ℕ)
    (hle : ∀a,cost a≤newCost a) : TM2ComputableWithin ea eb f newCost :=
  ⟨h.toTM2ComputableAux,fun a => ⟨(h.outputsFun a).1,(h.outputsFun a).2.trans (hle a)⟩⟩

noncomputable def toPolynomial (h : TM2ComputableWithin ea eb f cost) (p : Polynomial ℕ)
    (hle : ∀a,cost a≤p.eval (ea.encode a).length) : TM2ComputableInPolyTime ea eb f :=
  ⟨h.toTM2ComputableAux,p,fun a => ⟨(h.outputsFun a).1,(h.outputsFun a).2.trans (hle a)⟩⟩

noncomputable def comp {cost₁ : A → ℕ} {cost₂ : B → ℕ}
    (h₁ : TM2ComputableWithin ea eb f cost₁) (h₂ : TM2ComputableWithin eb ec g cost₂) :
    TM2ComputableWithin ea ec (g ∘ f) (fun a => cost₂ (f a)+cost₁ a) := by
  letI := eb.ΓFin
  let P := Join.program h₁.tm h₂.tm h₁.outputAlphabet h₂.inputAlphabet
  let ein : P.Γ P.k₀ ≃ ea.Γ :=
    (Join.symbol₁ h₁.tm h₂.tm h₁.outputAlphabet h₁.tm.k₀).symm.trans h₁.inputAlphabet
  let eout : P.Γ P.k₁ ≃ ec.Γ :=
    (Join.symbol₂ h₁.tm h₂.tm h₂.inputAlphabet h₂.tm.k₁).symm.trans h₂.outputAlphabet
  refine {tm:=P.serial,inputAlphabet:=ein,outputAlphabet:=eout,outputsFun:=?_}
  intro a
  have hf := Join.outputsFirst h₁.tm h₂.tm h₁.outputAlphabet h₂.inputAlphabet _ _ _ (h₁.outputsFun a)
  have hg := Join.outputsSecond h₁.tm h₂.tm h₁.outputAlphabet h₂.inputAlphabet _ _ _ (h₂.outputsFun (f a))
  have hfirst : TM2OutputsInTime P.first ((ea.encode a).map ein.symm)
      (some (eb.encode (f a))) (cost₁ a) := by
    simpa [ein,List.map_map,Function.comp_def] using hf
  have hsecond : TM2OutputsInTime P.second (eb.encode (f a))
      (some ((ec.encode (g (f a))).map eout.symm)) (cost₂ (f a)) := by
    simpa [eout,List.map_map,Function.comp_def] using hg
  exact P.outputsInTime _ _ _ _ _ hfirst hsecond

noncomputable def fanout {f : A → B} {g : A → C} {cost₁ cost₂ : A → ℕ}
    (default : ea.Γ) (hf : TM2ComputableWithin ea eb f cost₁) (hg : TM2ComputableWithin ea ec g cost₂) :
    TM2ComputableWithin ea (ProductMachine.encoding eb ec) (fun x => (f x,g x))
      (fun x => cost₁ x+cost₂ x+2*(ea.encode x).length+
        2*((eb.encode (f x)).length+(ec.encode (g x)).length)+10) := by
  letI := ea.ΓFin
  letI := eb.ΓFin
  letI := ec.ΓFin
  let M := FanoutMachine.computer hf.tm hg.tm hf.inputAlphabet hg.inputAlphabet hf.outputAlphabet hg.outputAlphabet default
  refine {tm:=M,inputAlphabet:=Equiv.refl _,outputAlphabet:=Equiv.refl _,outputsFun:=?_}
  intro x
  have h := FanoutMachine.computer_outputs hf.tm hg.tm hf.inputAlphabet hg.inputAlphabet
    hf.outputAlphabet hg.outputAlphabet default (ea.encode x)
    ((eb.encode (f x)).map hf.outputAlphabet.symm) ((ec.encode (g x)).map hg.outputAlphabet.symm)
    _ _ (hf.outputsFun x) (hg.outputsFun x)
  change TM2OutputsInTime M ((ea.encode x).map id)
    (some (((ProductMachine.encoding eb ec).encode (f x,g x)).map id)) _
  simp only [List.map_id]
  simpa only [List.map_map,Equiv.apply_symm_apply,List.map_id,List.map_id',Function.comp_def,
    List.length_map,ProductMachine.encoding] using h

end TM2ComputableWithin
end ImpDichotomy.Complexity
