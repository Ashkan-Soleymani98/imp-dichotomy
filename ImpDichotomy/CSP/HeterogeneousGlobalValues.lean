import ImpDichotomy.CSP.HeterogeneousAffineCatalogue

/-!
# A common padded column block for heterogeneous prime coordinates

Every chosen quotient value extends to values of all global prime-field
columns. Coordinates not used by the quotient representation receive zero.
This is a semantic extension, separate from the actual equation writer.
-/

namespace ImpDichotomy.CSP.HeterogeneousAffine

open Algebra PrimeAffine

variable {I : Type} {A : I → Type} {k : ℕ}
variable {w : ∀ i, (Fin k → A i) → A i} (W : ∀ i, LinearWitness (w i))

def slotColumn (number : I ↪ ℕ) (width : ℕ) (slot : (i : I) × Fin (W i).dimension) : ℕ :=
  number slot.1 * width + slot.2.val

theorem slotColumn_injective (number : I ↪ ℕ) (width : ℕ) (hwidth : 0 < width)
    (hdim : ∀ i, (W i).dimension ≤ width) : Function.Injective (slotColumn W number width) := by
  intro a b hab
  have hdiv (slot : (i : I) × Fin (W i).dimension) :
      slotColumn W number width slot / width=number slot.1 := by
    have hj : slot.2.val < width := slot.2.isLt.trans_le (hdim slot.1)
    rw [slotColumn,Nat.mul_comm (number slot.1) width,Nat.mul_add_div hwidth,
      Nat.div_eq_of_lt hj,Nat.add_zero]
  have hi : a.1=b.1 := number.injective (by rw [←hdiv a,←hdiv b,hab])
  rcases a with ⟨a,i⟩
  rcases b with ⟨b,j⟩
  dsimp only at hi
  subst b
  have hij : i=j := Fin.ext (Nat.add_left_cancel hab)
  subst j
  rfl

noncomputable def globalValues (number : I ↪ ℕ) (width : ℕ) (row : ∀ i, A i)
    (p column : ℕ) : ZMod p := by
  classical
  exact if h : ∃ slot : (i : I) × Fin (W i).dimension,
      slotColumn W number width slot=column ∧ (W slot.1).prime slot.2=p then
    primeCastHom h.choose_spec.2 ((W h.choose.1).equiv (row h.choose.1) h.choose.2)
    else 0

theorem globalValues_apply (number : I ↪ ℕ) (width : ℕ) (hwidth : 0 < width)
    (hdim : ∀ i, (W i).dimension ≤ width) (row : ∀ i, A i) (i : I) (j : Fin (W i).dimension) :
    globalValues W number width row ((W i).prime j) (number i * width + j.val)=
      (W i).equiv (row i) j := by
  classical
  have h : ∃ slot : (i : I) × Fin (W i).dimension,
      slotColumn W number width slot=number i * width+j.val ∧
        (W slot.1).prime slot.2=(W i).prime j := ⟨⟨i,j⟩,rfl,rfl⟩
  rw [globalValues,dif_pos h]
  have hs : h.choose=⟨i,j⟩ := slotColumn_injective W number width hwidth hdim h.choose_spec.1
  have hcast (slot : (i : I) × Fin (W i).dimension) (heq : slot=⟨i,j⟩)
      (hp : (W slot.1).prime slot.2=(W i).prime j) :
      primeCastHom hp ((W slot.1).equiv (row slot.1) slot.2)=(W i).equiv (row i) j := by
    subst slot
    rfl
  exact hcast h.choose hs h.choose_spec.2

end ImpDichotomy.CSP.HeterogeneousAffine
