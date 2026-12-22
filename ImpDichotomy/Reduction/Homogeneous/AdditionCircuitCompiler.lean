import ImpDichotomy.Reduction.Homogeneous.CircuitFlatGates
import ImpDichotomy.Reduction.Homogeneous.AdditionChains

/-! # A finite addition-only constraint system for an actual acyclic circuit

The auxiliary pool is finite and disjoint from zero, other variables, circuit
inputs and gate outputs. Its fixed stride is at most one plus the total
coefficient bit cost. Unused pool coordinates have no constraints.
-/

namespace ImpDichotomy.Reduction.Homogeneous.AdditionCircuitCompiler

open AdditionChains

noncomputable section

def gateSize {Ref : Type} : CircuitGate Ref → ℕ
  | .add _ _ => 0
  | .scale c _ => auxiliaryCount c.num c.den

def capacity {I : Type} {n : ℕ} (C : Circuit I n) : ℕ :=
  1+(List.ofFn (fun i => gateSize (C.flatGates i))).sum

theorem gateSize_lt_capacity {I : Type} {n : ℕ} (C : Circuit I n) (i : Fin n) :
    gateSize (C.flatGates i)<capacity C := by
  have h:=List.le_sum_of_mem (List.mem_ofFn.mpr ⟨i,rfl⟩ : gateSize (C.flatGates i)∈List.ofFn (fun i => gateSize (C.flatGates i)))
  dsimp [capacity]
  omega

abbrev Core (O I : Type) (n : ℕ) := Unit ⊕ (O ⊕ (I ⊕ Fin n))
abbrev Var (O : Type) {I : Type} {n : ℕ} (C : Circuit I n) := Core O I n ⊕ (Fin n × Fin (capacity C))

def coreZero {O I : Type} {n : ℕ} : Core O I n := .inl ()
def coreOther {O I : Type} {n : ℕ} (x : O) : Core O I n := .inr (.inl x)
def coreRef {O I : Type} {n : ℕ} (a : I ⊕ Fin n) : Core O I n := .inr (.inr a)
def zero {O I : Type} {n : ℕ} {C : Circuit I n} : Var O C := .inl coreZero
def other {O I : Type} {n : ℕ} {C : Circuit I n} (x : O) : Var O C := .inl (coreOther x)
def ref {O I : Type} {n : ℕ} {C : Circuit I n} (a : I ⊕ Fin n) : Var O C := .inl (coreRef a)

def wire {O I : Type} {n : ℕ} (C : Circuit I n) (i : Fin n) (a : I ⊕ Fin n) : Wire → Var O C
  | .inl .zero => zero
  | .inl .input => ref a
  | .inl .output => ref (.inr i)
  | .inr k => if hk : k<capacity C then .inr (i,⟨k,hk⟩) else zero

def mapRow {A B : Type} (f : A → B) (r : Row A) : Row B := (f r.1,f r.2.1,f r.2.2)

def gateRows {O I : Type} {n : ℕ} (C : Circuit I n) (i : Fin n) : List (Row (Var O C)) :=
  match C.flatGates i with
  | .add a b => [(ref a,ref b,ref (.inr i))]
  | .scale c a => (scaling c.num c.den).map (mapRow (wire C i a))

def rows {O I : Type} {n : ℕ} (C : Circuit I n) : List (Row (Var O C)) :=
  (zero,zero,zero)::(List.ofFn (gateRows (O := O) C)).flatten

def inputs {O I : Type} {n : ℕ} {C : Circuit I n} (φ : Var O C → ℚ) : I → ℚ := fun i => φ (ref (.inl i))
def outputs {O I : Type} {n : ℕ} {C : Circuit I n} (φ : Var O C → ℚ) : Fin n → ℚ := fun i => φ (ref (.inr i))

theorem ref_value {O I : Type} {n : ℕ} {C : Circuit I n} (φ : Var O C → ℚ) (a : I ⊕ Fin n) :
    φ (ref a)=Sum.elim (inputs φ) (outputs φ) a := by cases a <;> rfl

theorem gateRows_sound {O I : Type} {n : ℕ} (C : Circuit I n) (φ : Var O C → ℚ)
    (hz : φ zero=0) (i : Fin n) (h : Holds φ (gateRows C i)) :
    outputs φ i=(C.flatGates i).eval (Sum.elim (inputs φ) (outputs φ)) := by
  cases hg : C.flatGates i with
  | add a b =>
    have hh:=h (ref a,ref b,ref (.inr i)) (by simp [gateRows,hg])
    simpa only [CircuitGate.eval,outputs,ref_value] using hh.symm
  | scale c a =>
    have hs : Holds (φ ∘ wire C i a) (scaling c.num c.den) := by
      intro r hr
      exact h _ (by rw [gateRows,hg];exact List.mem_map.mpr ⟨r,hr,rfl⟩)
    have he:=(scaling_sound c.num c.den _ hs).2
    change (c.den : ℚ)*φ (ref (.inr i))=(c.num : ℚ)*φ (ref a) at he
    have hv:=(rational_scaling_iff c.num c.den c.pos (φ (ref a)) (φ (ref (.inr i)))).mp
      ((scaling_exists_iff c.num c.den _ _).mpr he)
    simpa only [CircuitGate.eval,Rat.num_div_den,smul_eq_mul,outputs,ref_value] using hv

theorem rows_sound {O I : Type} {n : ℕ} (C : Circuit I n) (φ : Var O C → ℚ) (h : Holds φ (rows C)) :
    φ zero=0 ∧ C.Satisfies (inputs φ) (outputs φ) := by
  have hz : φ zero=0:=(zero_gate _).mp (h _ List.mem_cons_self)
  refine ⟨hz,(C.flatGates_satisfies_iff _ _).mp (fun i => gateRows_sound C φ hz i ?_)⟩
  intro r hr
  exact h r (List.mem_cons_of_mem _ (List.mem_flatten.mpr ⟨_,List.mem_ofFn.mpr ⟨i,rfl⟩,hr⟩))

def extend {O I : Type} {n : ℕ} (C : Circuit I n) (ρ : Core O I n → ℚ) : Var O C → ℚ
  | .inl v => ρ v
  | .inr (i,k) => match C.flatGates i with
    | .add _ _ => 0
    | .scale c a => auxiliaryAssignment c.num c.den (ρ (coreRef a)) (ρ (coreRef (.inr i))) k.val

theorem extend_core {O I : Type} {n : ℕ} (C : Circuit I n) (ρ : Core O I n → ℚ) (v : Core O I n) :
    extend C ρ (.inl v)=ρ v := rfl

theorem rows_complete {O I : Type} {n : ℕ} (C : Circuit I n) (ρ : Core O I n → ℚ)
    (hz : ρ coreZero=0)
    (h : C.Satisfies (fun a => ρ (coreRef (.inl a))) (fun i => ρ (coreRef (.inr i)))) :
    Holds (extend C ρ) (rows C) := by
  have hall:=(C.flatGates_satisfies_iff _ _).mpr h
  have href (v : I ⊕ Fin n) : Sum.elim (fun a => ρ (coreRef (.inl a))) (fun i => ρ (coreRef (.inr i))) v=ρ (coreRef v) := by cases v <;> rfl
  intro r hr
  simp only [rows,List.mem_cons] at hr
  rcases hr with rfl|hr
  · exact (zero_gate _).mpr hz
  obtain ⟨rs,hrs,hr⟩:=List.mem_flatten.mp hr
  obtain ⟨i,rfl⟩:=List.mem_ofFn.mp hrs
  cases hg : C.flatGates i with
  | add a b =>
    have he:=hall i
    rw [hg] at he
    have heq : ρ (coreRef (.inr i))=ρ (coreRef a)+ρ (coreRef b) := by
      simpa only [CircuitGate.eval,href] using he
    have hrow : r=(ref a,ref b,ref (.inr i)):=by simpa only [gateRows,hg,List.mem_singleton] using hr
    subst r
    exact heq.symm
  | scale c a =>
    have he:=hall i
    rw [hg] at he
    have heq : ρ (coreRef (.inr i))=c*ρ (coreRef a) := by simpa only [CircuitGate.eval,href,smul_eq_mul] using he
    have hscale:=scaling_complete c.num c.den (ρ (coreRef a)) (ρ (coreRef (.inr i)))
      ((scaling_exists_iff c.num c.den _ _).mp ((rational_scaling_iff c.num c.den c.pos _ _).mpr (by simpa only [Rat.num_div_den] using heq)))
    rw [gateRows,hg] at hr
    obtain ⟨rr,hrr,rfl⟩:=List.mem_map.mp hr
    have hb:=scaling_bounded c.num c.den rr hrr
    have hcap : auxiliaryCount c.num c.den<capacity C:=by simpa only [hg,gateSize] using gateSize_lt_capacity C i
    have hw (v : Wire) (hv : Bounded (auxiliaryCount c.num c.den) v) :
        extend C ρ (wire C i a v)=assignment (ρ (coreRef a)) (ρ (coreRef (.inr i)))
          (auxiliaryAssignment c.num c.den (ρ (coreRef a)) (ρ (coreRef (.inr i)))) v := by
      cases v with
      | inl v => cases v with
        | zero => exact hz
        | input => rfl
        | output => rfl
      | inr k =>
        have hk : k<capacity C:=hv.trans hcap
        simp only [wire,dif_pos hk,extend,hg,assignment]
    change extend C ρ (wire C i a rr.1)+extend C ρ (wire C i a rr.2.1)=extend C ρ (wire C i a rr.2.2)
    rw [hw _ hb.1,hw _ hb.2.1,hw _ hb.2.2]
    exact hscale rr hrr

end
end ImpDichotomy.Reduction.Homogeneous.AdditionCircuitCompiler
