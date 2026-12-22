import ImpDichotomy.Complexity.MachineHomogeneousMetadata

/-! # Literal reserved-name and auxiliary-block bounds of the forward writer -/

namespace ImpDichotomy.Complexity.HomogeneousMetadataMachine

def total (raw : BinaryInput.Unbounded.InputData) : ℕ := (HomogeneousDeclarationMachine.declarations raw).length
def gateCount (raw : BinaryInput.Unbounded.InputData) : ℕ := 1+2*raw.2.2.length

theorem total_eq (raw : BinaryInput.Unbounded.InputData) :
    total raw=(metadata raw).2.2.1+gateCount raw*(metadata raw).2.2.2 := declaration_count raw

theorem zero_bound (raw : BinaryInput.Unbounded.InputData) : 0<total raw := by
  rw [total_eq]
  simp only [metadata]
  omega

theorem scale_bound (raw : BinaryInput.Unbounded.InputData) : 1<total raw := by
  rw [total_eq]
  simp only [metadata]
  omega

theorem base_bound (raw : BinaryInput.Unbounded.InputData) (x : ℕ) (hx : x<raw.1.length) : 2+x<total raw := by
  rw [total_eq]
  simp only [metadata]
  omega

theorem monomial_bound (raw : BinaryInput.Unbounded.InputData) (i : ℕ) (hi : i<raw.2.2.length) :
    (metadata raw).1+i<total raw := by
  rw [total_eq]
  simp only [metadata]
  omega

theorem gate_bound (raw : BinaryInput.Unbounded.InputData) (i : ℕ) (hi : i<gateCount raw) :
    (metadata raw).2.1+i<total raw := by
  rw [total_eq]
  simp only [metadata,gateCount] at hi ⊢
  omega

theorem capacity_pos (raw : BinaryInput.Unbounded.InputData) : 0<(metadata raw).2.2.2 := by
  change 0<(HomogeneousDeclarationMachine.capacityUnits raw.2.2).length
  rw [HomogeneousDeclarationMachine.capacity_length]
  omega

theorem block_bound (raw : BinaryInput.Unbounded.InputData) (i k : ℕ)
    (hi : i<gateCount raw) (hk : k<(metadata raw).2.2.2) :
    (metadata raw).2.2.1+i*(metadata raw).2.2.2+k<total raw := by
  have hm:=Nat.mul_le_mul_right (metadata raw).2.2.2 (Nat.succ_le_of_lt hi)
  rw [Nat.succ_mul] at hm
  rw [total_eq]
  omega

theorem block_capacity_bound (raw : BinaryInput.Unbounded.InputData) (i k : ℕ)
    (hi : i<gateCount raw) (hk : k≤(metadata raw).2.2.2) :
    (metadata raw).2.2.1+i*(metadata raw).2.2.2+k≤total raw := by
  have hm:=Nat.mul_le_mul_right (metadata raw).2.2.2 (Nat.succ_le_of_lt hi)
  rw [Nat.succ_mul] at hm
  rw [total_eq]
  omega

end ImpDichotomy.Complexity.HomogeneousMetadataMachine
