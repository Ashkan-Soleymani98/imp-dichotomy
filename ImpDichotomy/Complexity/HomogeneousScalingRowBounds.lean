import ImpDichotomy.Complexity.MachineHomogeneousTables

/-! # Every emitted scaling row stays inside its explicit fresh interval -/

namespace ImpDichotomy.Complexity.HomogeneousScalingMachine

open Reduction.Homogeneous.AdditionChains
open HomogeneousAdditionChainMachine (name renameRow)

theorem rows_bounded (p : ℤ) (q z u s fresh bound : ℕ)
    (hz : z<bound) (hu : u<bound) (hs : s<bound)
    (hf : fresh+auxiliaryCount p q≤bound) :
    ∀ r∈(write (p,(q,(z,u,s,fresh)))).2.2,∀ x∈HomogeneousTableMachine.rowScope r,x<bound := by
  rw [write_eq_named]
  intro r hr x hx
  change r∈(scaling p q).map (renameRow (name z u s fresh)) at hr
  obtain ⟨rr,hrr,he⟩:=List.mem_map.mp hr
  subst r
  have hb:=scaling_bounded p q rr hrr
  have hw (v : Wire) (hv : Bounded (auxiliaryCount p q) v) : name z u s fresh v<bound := by
    cases v with
    | inl v => cases v with
      | zero => exact hz
      | input => exact hu
      | output => exact hs
    | inr k => change fresh+k<bound; change k<auxiliaryCount p q at hv; omega
  simp only [HomogeneousTableMachine.rowScope,renameRow,List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl|rfl|rfl
  · exact hw _ hb.1
  · exact hw _ hb.2.1
  · exact hw _ hb.2.2

theorem coefficient_rows_bounded (c : RationalCoefficient) (z u s fresh bound : ℕ)
    (hz : z<bound) (hu : u<bound) (hs : s<bound)
    (hf : fresh+auxiliaryCount c.numerator c.denominator≤bound) :
    ∀ r∈(coefficientWrite (c,(z,u,s,fresh))).2.2,∀ x∈HomogeneousTableMachine.rowScope r,x<bound :=
  rows_bounded c.numerator c.denominator z u s fresh bound hz hu hs hf

end ImpDichotomy.Complexity.HomogeneousScalingMachine
