import ImpDichotomy.Reduction.Homogeneous.ScaledTables
import ImpDichotomy.Complexity.BinaryLongDivision

/-! # Binary addition-only gadgets for arbitrary rational scaling

Two addition rows are emitted for every MSB digit: double the accumulator,
then add either the input or the shared zero. The integer and denominator
chains have disjoint auxiliary intervals. No multiplication relation occurs
in the emitted constraints.
-/

namespace ImpDichotomy.Reduction.Homogeneous.AdditionChains

open Computability
open ImpDichotomy.Complexity.NatDivisionMachine (read horner bitValue read_snoc read_encodeNat)

inductive Base where | zero | input | output
  deriving DecidableEq, Fintype

abbrev Wire := Base ⊕ ℕ
abbrev Row (V : Type) := V × V × V

def zero : Wire := .inl .zero
def input : Wire := .inl .input
def output : Wire := .inl .output
def aux (i : ℕ) : Wire := .inr i

def Row.Holds {V : Type} (φ : V → ℚ) (row : Row V) : Prop := φ row.1+φ row.2.1=φ row.2.2
def Row.scope {V : Type} (row : Row V) : Fin 3 → V := ![row.1,row.2.1,row.2.2]
theorem Row.holds_iff_additionTable {V : Type} (φ : V → ℚ) (row : Row V) :
    row.Holds φ ↔ (φ ∘ row.scope)∈additionTable := Iff.rfl
def Holds {V : Type} (φ : V → ℚ) (rows : List (Row V)) : Prop := ∀ r∈rows,r.Holds φ

def previous (base i : ℕ) : Wire := if i=0 then zero else aux (base+2*i-1)

def digitRows (bit : Bool) (i : ℕ) (u : Wire) (base : ℕ) : List (Row Wire) :=
  [(previous base i,previous base i,aux (base+2*i)),
    (aux (base+2*i),(if bit then u else zero),aux (base+2*i+1))]

def chain (bits : List Bool) (u : Wire) (base : ℕ) : List (Row Wire) :=
  (List.ofFn (fun i : Fin bits.length => digitRows (bits.get i) i.val u base)).flatten

def finish (bits : List Bool) (base : ℕ) : Wire := previous base bits.length

theorem chain_length (bits : List Bool) (u : Wire) (base : ℕ) : (chain bits u base).length=2*bits.length := by
  simp only [chain,List.length_flatten,List.map_ofFn,Function.comp_def,digitRows,List.length_cons,List.length_nil]
  rw [List.ofFn_const,List.sum_replicate]
  simp [nsmul_eq_mul,Nat.mul_comm]

theorem digit_mem_chain (bits : List Bool) (u : Wire) (base : ℕ) (i : Fin bits.length)
    (r : Row Wire) (hr : r∈digitRows (bits.get i) i.val u base) : r∈chain bits u base :=
  List.mem_flatten.mpr ⟨_,List.mem_ofFn.mpr ⟨i,rfl⟩,hr⟩

theorem read_take_succ (bits : List Bool) (i : ℕ) (hi : i<bits.length) :
    read (bits.take (i+1))=horner (read (bits.take i)) bits[i] := by
  rw [List.take_succ_eq_append_getElem hi,read_snoc]

theorem previous_succ (base i : ℕ) : previous base (i+1)=aux (base+2*i+1) := by
  simp only [previous,Nat.add_eq_zero,one_ne_zero,and_false,↓reduceIte]
  congr 1

theorem prefix_value (bits : List Bool) (u : Wire) (base : ℕ) (φ : Wire → ℚ)
    (hz : φ zero=0) (h : Holds φ (chain bits u base)) (k : ℕ) (hk : k≤bits.length) :
    φ (previous base k)=(read (bits.take k) : ℚ)*φ u := by
  induction k with
  | zero => simp [previous,Complexity.NatDivisionMachine.read,hz]
  | succ k ih =>
    have hlt : k<bits.length:=by omega
    have hprev:=ih (by omega)
    have hd:=h _ (digit_mem_chain bits u base ⟨k,hlt⟩
      (previous base k,previous base k,aux (base+2*k)) (by simp [digitRows]))
    have hn:=h _ (digit_mem_chain bits u base ⟨k,hlt⟩
      (aux (base+2*k),(if bits[k] then u else zero),aux (base+2*k+1)) (by simp [digitRows]))
    change φ (previous base k)+φ (previous base k)=φ (aux (base+2*k)) at hd
    change φ (aux (base+2*k))+φ (if bits[k] then u else zero)=φ (aux (base+2*k+1)) at hn
    rw [previous_succ,read_take_succ bits k hlt]
    cases hb : bits[k] <;> simp [hb,horner,bitValue] at hn ⊢
    · rw [hz] at hn
      linear_combination -hd-hn+2*hprev
    · linear_combination -hd-hn+2*hprev

theorem chain_sound (bits : List Bool) (u : Wire) (base : ℕ) (φ : Wire → ℚ)
    (hz : φ zero=0) (h : Holds φ (chain bits u base)) :
    φ (finish bits base)=(read bits : ℚ)*φ u := by
  simpa only [finish,List.take_length] using prefix_value bits u base φ hz h bits.length le_rfl

def trace (bits : List Bool) (u : ℚ) (k : ℕ) : ℚ :=
  if k%2=0 then 2*(read (bits.take (k/2)) : ℚ)*u else (read (bits.take (k/2+1)) : ℚ)*u

theorem trace_even (bits : List Bool) (u : ℚ) (i : ℕ) : trace bits u (2*i)=2*(read (bits.take i) : ℚ)*u := by
  have hd : (2*i)/2=i:=by omega
  have hm : (2*i)%2=0:=by omega
  simp only [trace,hm,ite_true,hd]

theorem trace_odd (bits : List Bool) (u : ℚ) (i : ℕ) : trace bits u (2*i+1)=(read (bits.take (i+1)) : ℚ)*u := by
  have hd : (2*i+1)/2=i:=by omega
  have hm : (2*i+1)%2≠0:=by omega
  simp only [trace,hm,if_false,hd]

theorem chain_complete (bits : List Bool) (u : Wire) (base : ℕ) (φ : Wire → ℚ)
    (hz : φ zero=0)
    (haux : ∀ k, k<2*bits.length → φ (aux (base+k))=trace bits (φ u) k) : Holds φ (chain bits u base) := by
  intro r hr
  obtain ⟨rows,hrows,hr⟩:=List.mem_flatten.mp hr
  obtain ⟨i,rfl⟩:=List.mem_ofFn.mp hrows
  have hp : φ (previous base i.val)=(read (bits.take i.val) : ℚ)*φ u := by
    by_cases hi : i.val=0
    · simp [previous,hi,Complexity.NatDivisionMachine.read,hz]
    · have hi' : i.val=i.val-1+1:=by omega
      rw [hi',previous_succ]
      have he : base+2*(i.val-1)+1=base+(2*(i.val-1)+1):=by omega
      rw [he,haux _ (by omega),trace_odd]
  have hd:=haux (2*i.val) (by omega)
  have hn:=haux (2*i.val+1) (by omega)
  rw [trace_even] at hd
  rw [trace_odd] at hn
  simp only [digitRows,List.mem_cons,List.not_mem_nil,or_false] at hr
  rcases hr with rfl|rfl
  · change φ (previous base i.val)+φ (previous base i.val)=φ (aux (base+2*i.val))
    rw [hp,hd]
    ring
  · change φ (aux (base+2*i.val))+φ (if bits.get i then u else zero)=φ (aux (base+2*i.val+1))
    rw [show base+2*i.val+1=base+(2*i.val+1) by omega,hd,hn,read_take_succ bits i.val i.isLt]
    cases hb : bits[i.val] <;> simp [List.get_eq_getElem,hb,horner,bitValue]
    · rw [hz]
    · ring

def digits (n : ℕ) : List Bool := (encodeNat n).reverse
def numeratorBits (p : ℤ) : List Bool := digits p.natAbs
def denominatorBits (q : ℕ) : List Bool := digits q
def numeratorAux (p : ℤ) : ℕ := 2*(numeratorBits p).length
def auxiliaryCount (p : ℤ) (q : ℕ) : ℕ := numeratorAux p+2*(denominatorBits q).length

def finalRow (p : ℤ) (q : ℕ) : Row Wire :=
  if p<0 then (finish (numeratorBits p) 0,finish (denominatorBits q) (numeratorAux p),zero)
  else (finish (numeratorBits p) 0,zero,finish (denominatorBits q) (numeratorAux p))

def scaling (p : ℤ) (q : ℕ) : List (Row Wire) :=
  (zero,zero,zero)::(chain (numeratorBits p) input 0 ++
    chain (denominatorBits q) output (numeratorAux p) ++ [finalRow p q])

theorem scaling_length (p : ℤ) (q : ℕ) : (scaling p q).length=auxiliaryCount p q+2 := by
  simp [scaling,chain_length,auxiliaryCount,numeratorAux]
  omega

theorem auxiliaryCount_eq_size (p : ℤ) (q : ℕ) : auxiliaryCount p q=2*(p.natAbs.size+q.size) := by
  simp [auxiliaryCount,numeratorAux,numeratorBits,denominatorBits,digits,Complexity.PrefixCodec.encodeNat_length]
  ring

theorem scaling_length_binary (p : ℤ) (q : ℕ) : (scaling p q).length=2*(p.natAbs.size+q.size)+2 := by
  rw [scaling_length,auxiliaryCount_eq_size]

def assignment (u s : ℚ) (a : ℕ → ℚ) : Wire → ℚ
  | .inl .zero => 0
  | .inl .input => u
  | .inl .output => s
  | .inr k => a k

theorem scaling_sound (p : ℤ) (q : ℕ) (φ : Wire → ℚ) (h : Holds φ (scaling p q)) :
    φ zero=0 ∧ (q : ℚ)*φ output=(p : ℚ)*φ input := by
  have hz : φ zero=0 := (zero_gate _).mp (h _ List.mem_cons_self)
  have hn : Holds φ (chain (numeratorBits p) input 0) := fun r hr => h r
    (by simp only [scaling,List.mem_cons,List.mem_append]; exact Or.inr (Or.inl (Or.inl hr)))
  have hd : Holds φ (chain (denominatorBits q) output (numeratorAux p)) := fun r hr => h r
    (by simp only [scaling,List.mem_cons,List.mem_append]; exact Or.inr (Or.inl (Or.inr hr)))
  have hvn:=chain_sound _ _ _ φ hz hn
  have hvd:=chain_sound _ _ _ φ hz hd
  have hf:=h (finalRow p q) (by simp [scaling])
  rw [show read (numeratorBits p)=p.natAbs from read_encodeNat _] at hvn
  rw [show read (denominatorBits q)=q from read_encodeNat _] at hvd
  refine ⟨hz,?_⟩
  cases p with
  | ofNat n =>
    rw [finalRow,if_neg (show ¬Int.ofNat n<0 by simp)] at hf
    change φ (finish (numeratorBits (Int.ofNat n)) 0)+φ zero=φ (finish (denominatorBits q) (numeratorAux (Int.ofNat n))) at hf
    rw [hvn,hvd,hz,add_zero] at hf
    simpa only [Int.ofNat_eq_coe,Int.cast_natCast,Int.natAbs_natCast] using hf.symm
  | negSucc n =>
    rw [finalRow,if_pos (by omega)] at hf
    change φ (finish (numeratorBits (Int.negSucc n)) 0)+φ (finish (denominatorBits q) (numeratorAux (Int.negSucc n)))=φ zero at hf
    rw [hvn,hvd,hz] at hf
    simp only [Int.cast_negSucc,Int.natAbs_negSucc,Nat.cast_add,Nat.cast_one,Nat.cast_succ] at hf ⊢
    linear_combination hf

def auxiliaryAssignment (p : ℤ) (q : ℕ) (u s : ℚ) (k : ℕ) : ℚ :=
  if k<numeratorAux p then trace (numeratorBits p) u k else trace (denominatorBits q) s (k-numeratorAux p)

theorem scaling_complete (p : ℤ) (q : ℕ) (u s : ℚ) (heq : (q : ℚ)*s=(p : ℚ)*u) :
    Holds (assignment u s (auxiliaryAssignment p q u s)) (scaling p q) := by
  let φ:=assignment u s (auxiliaryAssignment p q u s)
  have hz : φ zero=0:=rfl
  have hn : Holds φ (chain (numeratorBits p) input 0) := by
    apply chain_complete _ _ _ φ hz
    intro k hk
    change auxiliaryAssignment p q u s (0+k)=_
    rw [zero_add,auxiliaryAssignment,if_pos (show k<numeratorAux p from hk)]
    rfl
  have hd : Holds φ (chain (denominatorBits q) output (numeratorAux p)) := by
    apply chain_complete _ _ _ φ hz
    intro k hk
    change auxiliaryAssignment p q u s (numeratorAux p+k)=_
    rw [auxiliaryAssignment,if_neg (by omega),Nat.add_sub_cancel_left]
    rfl
  have hvn:=chain_sound _ _ _ φ hz hn
  have hvd:=chain_sound _ _ _ φ hz hd
  rw [show read (numeratorBits p)=p.natAbs from read_encodeNat _] at hvn
  rw [show read (denominatorBits q)=q from read_encodeNat _] at hvd
  intro r hr
  simp only [scaling,List.mem_cons,List.mem_append,List.not_mem_nil,or_false] at hr
  rcases hr with rfl|((hr|hr)|rfl)
  · exact (zero_gate _).mpr hz
  · exact hn r hr
  · exact hd r hr
  · cases p with
    | ofNat n =>
      rw [finalRow,if_neg (show ¬Int.ofNat n<0 by simp)]
      change φ (finish (numeratorBits (Int.ofNat n)) 0)+φ zero=φ (finish (denominatorBits q) (numeratorAux (Int.ofNat n)))
      rw [hvn,hvd,hz,add_zero]
      exact heq.symm
    | negSucc n =>
      rw [finalRow,if_pos (by omega)]
      change φ (finish (numeratorBits (Int.negSucc n)) 0)+φ (finish (denominatorBits q) (numeratorAux (Int.negSucc n)))=φ zero
      rw [hvn,hvd,hz]
      change ((n+1 : ℕ) : ℚ)*u+(q : ℚ)*s=0
      simp only [Int.cast_negSucc,Nat.cast_add,Nat.cast_one] at heq ⊢
      linear_combination heq

theorem scaling_exists_iff (p : ℤ) (q : ℕ) (u s : ℚ) :
    (∃ a : ℕ → ℚ,Holds (assignment u s a) (scaling p q)) ↔ (q : ℚ)*s=(p : ℚ)*u := by
  constructor
  · rintro ⟨a,ha⟩
    exact (scaling_sound p q _ ha).2
  · exact fun heq => ⟨auxiliaryAssignment p q u s,scaling_complete p q u s heq⟩

theorem rational_scaling_iff (p : ℤ) (q : ℕ) (hq : 0<q) (u s : ℚ) :
    (∃ a : ℕ → ℚ,Holds (assignment u s a) (scaling p q)) ↔ s=((p : ℚ)/(q : ℚ))*u := by
  rw [scaling_exists_iff]
  have hq' : (q : ℚ)≠0:=by exact_mod_cast (Nat.ne_of_gt hq)
  constructor
  · intro h
    apply (mul_left_cancel₀ hq')
    rw [h]
    field_simp
  · intro h
    rw [h]
    field_simp

theorem unique_output (p : ℤ) (q : ℕ) (hq : 0<q) (u : ℚ) :
    ∃! s : ℚ,∃ a : ℕ → ℚ,Holds (assignment u s a) (scaling p q) := by
  refine ⟨((p : ℚ)/(q : ℚ))*u,(rational_scaling_iff p q hq u _).mpr rfl,?_⟩
  intro s hs
  exact (rational_scaling_iff p q hq u s).mp hs

def Bounded (k : ℕ) : Wire → Prop
  | .inl _ => True
  | .inr i => i<k

def Row.Bounded (k : ℕ) (r : Row Wire) : Prop := AdditionChains.Bounded k r.1 ∧ AdditionChains.Bounded k r.2.1 ∧ AdditionChains.Bounded k r.2.2

theorem previous_bounded (bound base i : ℕ) (h : base+2*i≤bound) : Bounded bound (previous base i) := by
  by_cases hi : i=0
  · simp [previous,hi,zero,Bounded]
  · simp only [previous,if_neg hi,aux,Bounded]
    omega

theorem chain_bounded (bits : List Bool) (u : Wire) (base bound : ℕ)
    (hu : Bounded bound u) (hbase : base+2*bits.length≤bound) :
    ∀ r∈chain bits u base,r.Bounded bound := by
  intro r hr
  obtain ⟨rows,hrows,hr⟩:=List.mem_flatten.mp hr
  obtain ⟨i,rfl⟩:=List.mem_ofFn.mp hrows
  have hp:=previous_bounded bound base i.val (by omega)
  simp only [digitRows,List.mem_cons,List.not_mem_nil,or_false] at hr
  rcases hr with rfl|rfl
  · exact ⟨hp,hp,by change base+2*i.val<bound; omega⟩
  · refine ⟨?_,?_,?_⟩
    · change base+2*i.val<bound; omega
    · split_ifs
      · exact hu
      · trivial
    · change base+2*i.val+1<bound; omega

theorem scaling_bounded (p : ℤ) (q : ℕ) : ∀ r∈scaling p q,r.Bounded (auxiliaryCount p q) := by
  intro r hr
  have hn:=chain_bounded (numeratorBits p) input 0 (auxiliaryCount p q) (by trivial) (by
    dsimp [auxiliaryCount,numeratorAux]; omega)
  have hd:=chain_bounded (denominatorBits q) output (numeratorAux p) (auxiliaryCount p q) (by trivial) le_rfl
  have hfn : Bounded (auxiliaryCount p q) (finish (numeratorBits p) 0) :=
    previous_bounded _ _ _ (by dsimp [auxiliaryCount,numeratorAux]; omega)
  have hfd : Bounded (auxiliaryCount p q) (finish (denominatorBits q) (numeratorAux p)) := previous_bounded _ _ _ le_rfl
  simp only [scaling,List.mem_cons,List.mem_append,List.not_mem_nil,or_false] at hr
  rcases hr with rfl|((hr|hr)|rfl)
  · trivial
  · exact hn r hr
  · exact hd r hr
  · unfold finalRow
    split_ifs
    · exact ⟨hfn,hfd,trivial⟩
    · exact ⟨hfn,trivial,hfd⟩

end ImpDichotomy.Reduction.Homogeneous.AdditionChains
