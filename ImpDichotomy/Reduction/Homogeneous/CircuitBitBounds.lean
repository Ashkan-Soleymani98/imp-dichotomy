import ImpDichotomy.Reduction.Homogeneous.CircuitSemantics
import ImpDichotomy.LinearAlgebra.DeterminantBitBounds

/-!
# Additive bit budgets for actual shared homogeneous circuits

All values at every reference share one positive denominator. An ADD
gate increases the numerator budget by1. A SCALE gate multiplies the
shared denominator by its canonical positive denominator and rescales
every old numerator, increasing the budget by the two coefficient widths
and1. Sharing therefore creates no exponential encoded width. Every
statement concerns the actual typed circuit evaluation and canonical Rat
numerators/denominators; no arithmetic runtime bound is assumed.
-/

namespace ImpDichotomy.Reduction.Homogeneous

open Complexity LinearAlgebra

def CommonDenominatorBound {J : Type} (values : J → ℚ) (budget : ℕ) : Prop :=
  ∃ D : ℕ,0<D ∧ D≤2^budget ∧ ∃ N : J → ℤ,
    (∀ j,(N j).natAbs≤2^budget) ∧ ∀ j,values j=(N j : ℚ)/(D : ℚ)

namespace CommonDenominatorBound

variable {J K : Type} {values : J → ℚ} {budget : ℕ}

theorem comp (h : CommonDenominatorBound values budget) (f : K → J) :
    CommonDenominatorBound (values ∘ f) budget := by
  obtain ⟨D,hDpos,hD,N,hN,hrep⟩ := h
  exact ⟨D,hDpos,hD,N ∘ f,fun k => hN (f k),fun k => hrep (f k)⟩

theorem congr (h : CommonDenominatorBound values budget) {other : J → ℚ}
    (heq : ∀ j,other j=values j) : CommonDenominatorBound other budget := by
  obtain ⟨D,hDpos,hD,N,hN,hrep⟩ := h
  exact ⟨D,hDpos,hD,N,hN,fun j => (heq j).trans (hrep j)⟩

theorem zero_family (h : CommonDenominatorBound values budget) (K : Type) :
    CommonDenominatorBound (Sum.elim values (fun _ : K => 0)) budget := by
  obtain ⟨D,hDpos,hD,N,hN,hrep⟩ := h
  refine ⟨D,hDpos,hD,Sum.elim N (fun _ => 0),?_,?_⟩
  · rintro (j | k)
    · exact hN j
    · exact Nat.zero_le _
  · rintro (j | k)
    · exact hrep j
    · simp only [Sum.elim_inr,Int.cast_zero,zero_div]

theorem add_family (h : CommonDenominatorBound values budget) (a b : K → J) :
    CommonDenominatorBound (Sum.elim values (fun k => values (a k)+values (b k))) (budget+1) := by
  obtain ⟨D,hDpos,hD,N,hN,hrep⟩ := h
  have hp : 2^budget≤2^(budget+1) := Nat.pow_le_pow_right (by decide) (Nat.le_succ _)
  refine ⟨D,hDpos,hD.trans hp,Sum.elim N (fun k => N (a k)+N (b k)),?_,?_⟩
  · rintro (j | k)
    · exact (hN j).trans hp
    · calc
        (N (a k)+N (b k)).natAbs≤(N (a k)).natAbs+(N (b k)).natAbs := Int.natAbs_add_le _ _
        _≤2^budget+2^budget := Nat.add_le_add (hN (a k)) (hN (b k))
        _=2^(budget+1) := by rw [pow_add,pow_one]; omega
  · rintro (j | k)
    · exact hrep j
    · change values (a k)+values (b k)=((N (a k)+N (b k) : ℤ) : ℚ)/(D : ℚ)
      rw [hrep (a k),hrep (b k),Int.cast_add,add_div]

theorem add_append (h : CommonDenominatorBound values budget) (a b : J) :
    CommonDenominatorBound (Sum.elim values (fun _ : Unit => values a+values b)) (budget+1) :=
  h.add_family (fun _ : Unit => a) (fun _ : Unit => b)

theorem scale_family (h : CommonDenominatorBound values budget) (c : ℚ) (a : K → J) :
    CommonDenominatorBound (Sum.elim values (fun k => c*values (a k)))
      (budget+c.num.natAbs.size+c.den.size+1) := by
  obtain ⟨D,hDpos,hD,N,hN,hrep⟩ := h
  have hn : c.num.natAbs≤2^c.num.natAbs.size := (Nat.size_le.mp le_rfl).le
  have hd : c.den≤2^c.den.size := (Nat.size_le.mp le_rfl).le
  have hpowD : budget+c.den.size≤budget+c.num.natAbs.size+c.den.size+1 := by omega
  have hpowN : budget+c.num.natAbs.size≤budget+c.num.natAbs.size+c.den.size+1 := by omega
  refine ⟨D*c.den,Nat.mul_pos hDpos c.pos,?_,
    Sum.elim (fun j => N j*(c.den : ℤ)) (fun k => c.num*N (a k)),?_,?_⟩
  · calc
      D*c.den≤2^budget*2^c.den.size := Nat.mul_le_mul hD hd
      _=2^(budget+c.den.size) := (pow_add _ _ _).symm
      _≤_ := Nat.pow_le_pow_right (by decide) hpowD
  · rintro (j | k)
    · calc
        (N j*(c.den : ℤ)).natAbs=(N j).natAbs*c.den := by simp only [Int.natAbs_mul,Int.natAbs_natCast]
        _≤2^budget*2^c.den.size := Nat.mul_le_mul (hN j) hd
        _=2^(budget+c.den.size) := (pow_add _ _ _).symm
        _≤_ := Nat.pow_le_pow_right (by decide) hpowD
    · calc
        (c.num*N (a k)).natAbs=c.num.natAbs*(N (a k)).natAbs := Int.natAbs_mul _ _
        _≤2^c.num.natAbs.size*2^budget := Nat.mul_le_mul hn (hN (a k))
        _=2^(budget+c.num.natAbs.size) := by rw [←pow_add,Nat.add_comm]
        _≤_ := Nat.pow_le_pow_right (by decide) hpowN
  · rintro (j | k)
    · change values j=((N j*(c.den : ℤ) : ℤ) : ℚ)/((D*c.den : ℕ) : ℚ)
      rw [hrep j]
      push_cast
      exact (mul_div_mul_right (N j : ℚ) (D : ℚ) (Nat.cast_ne_zero.mpr c.pos.ne')).symm
    · change c*values (a k)=((c.num*N (a k) : ℤ) : ℚ)/((D*c.den : ℕ) : ℚ)
      rw [hrep (a k)]
      calc
        c*((N (a k) : ℚ)/(D : ℚ))=((c.num : ℚ)/(c.den : ℚ))*((N (a k) : ℚ)/(D : ℚ)) := by
          rw [c.num_div_den]
        _=_ := by push_cast; ring

theorem scale_append (h : CommonDenominatorBound values budget) (c : ℚ) (a : J) :
    CommonDenominatorBound (Sum.elim values (fun _ : Unit => c*values a))
      (budget+c.num.natAbs.size+c.den.size+1) :=
  h.scale_family c (fun _ : Unit => a)

theorem canonical_magnitudes (h : CommonDenominatorBound values budget) (j : J) :
    (values j).num.natAbs≤2^budget ∧ (values j).den≤2^budget := by
  obtain ⟨D,hDpos,hD,N,hN,hrep⟩ := h
  rw [hrep j]
  have hDn : (D : ℤ)≠0 := Int.natCast_ne_zero.mpr hDpos.ne'
  exact ⟨(rational_ratio_num_abs_le (N j) (D : ℤ) hDn).trans (hN j),
    (rational_ratio_den_le (N j) (D : ℤ) hDn).trans (by simpa only [Int.natAbs_natCast] using hD)⟩

theorem canonical_encoded_length (h : CommonDenominatorBound values budget) (j : J) :
    (RawFractionMachine.encode (RationalCoefficient.ofRat (values j))).length≤2*budget+4 := by
  obtain ⟨D,hDpos,hD,N,hN,hrep⟩ := h
  rw [hrep j]
  apply rational_ratio_canonical_length (N j) (D : ℤ) (Int.natCast_ne_zero.mpr hDpos.ne') budget (hN j)
  simpa only [Int.natAbs_natCast] using hD

end CommonDenominatorBound

namespace CircuitGate

def coefficientBits {Ref : Type} : CircuitGate Ref → ℕ
  | .add _ _ => 0
  | .scale c _ => c.num.natAbs.size+c.den.size

def bitCost {Ref : Type} (g : CircuitGate Ref) : ℕ := g.coefficientBits+1

end CircuitGate

namespace Circuit

def bitBudget {I : Type} {n : ℕ} : Circuit I n → ℕ
  | .empty => 0
  | .append C g => C.bitBudget+g.bitCost

def coefficientBits {I : Type} {n : ℕ} : Circuit I n → ℕ
  | .empty => 0
  | .append C g => C.coefficientBits+g.coefficientBits

theorem bitBudget_eq {I : Type} {n : ℕ} (C : Circuit I n) : C.bitBudget=n+C.coefficientBits := by
  induction C with
  | empty => rfl
  | @append n C g ih => simp only [bitBudget,coefficientBits,CircuitGate.bitCost,ih]; omega

def appendReference {I : Type} {n : ℕ} : I ⊕ Fin (n+1) → (I ⊕ Fin n) ⊕ Unit
  | .inl i => .inl (.inl i)
  | .inr j => Fin.lastCases (.inr ()) (fun i => .inl (.inr i)) j

theorem output_append {I : Type} {n : ℕ} (C : Circuit I n) (g : CircuitGate (I ⊕ Fin n))
    (input : I → ℚ) (ref : I ⊕ Fin (n+1)) :
    (C.append g).output ref input=
      Sum.elim (fun r => C.output r input) (fun _ : Unit => g.eval (Sum.elim input (C.run input))) (appendReference ref) := by
  cases ref with
  | inl i => rfl
  | inr j =>
    refine Fin.lastCases ?_ (fun i => ?_) j <;>
      simp only [output,run,appendReference,Fin.lastCases_last,Fin.lastCases_castSucc,
        Fin.snoc_last,Fin.snoc_castSucc,Sum.elim_inl,Sum.elim_inr]

theorem commonDenominatorBound_of_inputs {I : Type} {n : ℕ} (C : Circuit I n)
    (input : I → ℚ) (B : ℕ) (hinput : CommonDenominatorBound input B) :
    CommonDenominatorBound (fun ref => C.output ref input) (B+C.bitBudget) := by
  induction C with
  | empty =>
    have h := hinput.comp (Sum.elim id (fun j : Fin 0 => Fin.elim0 j))
    apply h.congr
    rintro (i | j)
    · rfl
    · exact Fin.elim0 j
  | @append n C g ih =>
    cases g with
    | add a b =>
      have h := (ih.add_append a b).comp appendReference
      change CommonDenominatorBound _ (B+(C.bitBudget+1))
      rw [←Nat.add_assoc]
      apply h.congr
      intro ref
      exact output_append C (.add a b) _ ref
    | scale c a =>
      have h := (ih.scale_append c a).comp appendReference
      change CommonDenominatorBound _ (B+(C.bitBudget+(c.num.natAbs.size+c.den.size+1)))
      rw [show B+(C.bitBudget+(c.num.natAbs.size+c.den.size+1))=
        B+C.bitBudget+c.num.natAbs.size+c.den.size+1 by omega]
      apply h.congr
      intro ref
      exact output_append C (.scale c a) _ ref

theorem commonDenominatorBound {I : Type} {n : ℕ} (C : Circuit I n)
    (input : I → ℤ) (hinput : ∀ i,(input i).natAbs≤1) :
    CommonDenominatorBound (fun ref => C.output ref (fun i => (input i : ℚ))) C.bitBudget := by
  have h : CommonDenominatorBound (fun i => (input i : ℚ)) 0 :=
    ⟨1,by decide,by decide,input,hinput,by intro i; simp only [Nat.cast_one,div_one]⟩
  simpa only [Nat.zero_add] using C.commonDenominatorBound_of_inputs (fun i => (input i : ℚ)) 0 h

theorem output_canonical_encoded_length_of_inputs {I : Type} {n : ℕ} (C : Circuit I n)
    (input : I → ℚ) (B : ℕ) (hinput : CommonDenominatorBound input B) (ref : I ⊕ Fin n) :
    (RawFractionMachine.encode (RationalCoefficient.ofRat (C.output ref input))).length≤
      2*(B+n+C.coefficientBits)+4 := by
  simpa only [bitBudget_eq,Nat.add_assoc] using
    (C.commonDenominatorBound_of_inputs input B hinput).canonical_encoded_length ref

theorem output_magnitudes {I : Type} {n : ℕ} (C : Circuit I n)
    (input : I → ℤ) (hinput : ∀ i,(input i).natAbs≤1) (ref : I ⊕ Fin n) :
    (C.output ref (fun i => (input i : ℚ))).num.natAbs≤2^C.bitBudget ∧
      (C.output ref (fun i => (input i : ℚ))).den≤2^C.bitBudget :=
  (C.commonDenominatorBound input hinput).canonical_magnitudes ref

theorem output_canonical_encoded_length {I : Type} {n : ℕ} (C : Circuit I n)
    (input : I → ℤ) (hinput : ∀ i,(input i).natAbs≤1) (ref : I ⊕ Fin n) :
    (RawFractionMachine.encode (RationalCoefficient.ofRat (C.output ref (fun i => (input i : ℚ))))).length≤
      2*(n+C.coefficientBits)+4 := by
  simpa only [bitBudget_eq] using (C.commonDenominatorBound input hinput).canonical_encoded_length ref

end Circuit
end ImpDichotomy.Reduction.Homogeneous
