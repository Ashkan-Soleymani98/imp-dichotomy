import ImpDichotomy.Complexity.MachineHomogeneousAdditionChain

/-! # Fresh named addition-only scaling gadgets preserve every old variable -/

namespace ImpDichotomy.Reduction.Homogeneous.AdditionChains

open Complexity.HomogeneousAdditionChainMachine (name renameRow)

def named (p : ℤ) (q z u s fresh : ℕ) : List (Row ℕ) :=
  (scaling p q).map (renameRow (name z u s fresh))

theorem named_sound (p : ℤ) (q z u s fresh : ℕ) (φ : ℕ → ℚ) (h : Holds φ (named p q z u s fresh)) :
    φ z=0 ∧ (q : ℚ)*φ s=(p : ℚ)*φ u := by
  apply scaling_sound p q (φ ∘ name z u s fresh)
  intro r hr
  exact h _ (List.mem_map.mpr ⟨r,hr,rfl⟩)

theorem named_complete (p : ℤ) (q z u s fresh : ℕ) (ρ : ℕ → ℚ)
    (hz : ρ z=0) (heq : (q : ℚ)*ρ s=(p : ℚ)*ρ u)
    (hzfresh : z<fresh) (hufresh : u<fresh) (hsfresh : s<fresh) :
    ∃ φ : ℕ → ℚ,
      (∀ x,x<fresh ∨ fresh+auxiliaryCount p q≤x → φ x=ρ x) ∧ Holds φ (named p q z u s fresh) := by
  classical
  let e : Fin (auxiliaryCount p q) ↪ ℕ:=⟨fun i => fresh+i.val,fun i j h => Fin.ext (Nat.add_left_cancel h)⟩
  let a : Fin (auxiliaryCount p q) → ℚ:=fun i => auxiliaryAssignment p q (ρ u) (ρ s) i.val
  let φ:=Function.extend e a ρ
  have hold (x : ℕ) (hx : x<fresh ∨ fresh+auxiliaryCount p q≤x) : φ x=ρ x := by
    apply Function.extend_apply'
    rintro ⟨i,hi⟩
    change fresh+i.val=x at hi
    rcases hx with hx|hx <;> have hb:=i.isLt <;> omega
  have hwire (v : Wire) (hv : Bounded (auxiliaryCount p q) v) :
      φ (name z u s fresh v)=assignment (ρ u) (ρ s) (auxiliaryAssignment p q (ρ u) (ρ s)) v := by
    cases v with
    | inl b => cases b with
      | zero => exact (hold z (Or.inl hzfresh)).trans hz
      | input => exact hold u (Or.inl hufresh)
      | output => exact hold s (Or.inl hsfresh)
    | inr k => exact e.injective.extend_apply a ρ ⟨k,hv⟩
  refine ⟨φ,hold,?_⟩
  intro r hr
  change r∈(scaling p q).map (renameRow (name z u s fresh)) at hr
  obtain ⟨rr,hrr,he⟩:=List.mem_map.mp hr
  subst r
  have hb:=scaling_bounded p q rr hrr
  have hh:=scaling_complete p q (ρ u) (ρ s) heq rr hrr
  change φ (name z u s fresh rr.1)+φ (name z u s fresh rr.2.1)=φ (name z u s fresh rr.2.2)
  rw [hwire _ hb.1,hwire _ hb.2.1,hwire _ hb.2.2]
  exact hh

theorem named_rational_complete (p : ℤ) (q z u s fresh : ℕ) (hq : 0<q) (ρ : ℕ → ℚ)
    (hz : ρ z=0) (heq : ρ s=((p : ℚ)/(q : ℚ))*ρ u)
    (hzfresh : z<fresh) (hufresh : u<fresh) (hsfresh : s<fresh) :
    ∃ φ : ℕ → ℚ,
      (∀ x,x<fresh ∨ fresh+auxiliaryCount p q≤x → φ x=ρ x) ∧ Holds φ (named p q z u s fresh) :=
  named_complete p q z u s fresh ρ hz
    ((scaling_exists_iff p q (ρ u) (ρ s)).mp ((rational_scaling_iff p q hq (ρ u) (ρ s)).mpr heq))
    hzfresh hufresh hsfresh

theorem named_length (p : ℤ) (q z u s fresh : ℕ) :
    (named p q z u s fresh).length=2*(p.natAbs.size+q.size)+2 := by
  rw [named,List.length_map,scaling_length_binary]

end ImpDichotomy.Reduction.Homogeneous.AdditionChains
