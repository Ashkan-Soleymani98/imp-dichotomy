import ImpDichotomy.Complexity.ActiveLinearCoordinateEquivalence

/-! # Exact membership of a bounded local column in an active prime block -/

namespace ImpDichotomy.Complexity.ActiveLinearCoordinateMachine

open Algebra LinearKernelWitnessCatalogue LinearEquationDictionary

variable {D : Type} [Fintype D] [DecidableEq D] {m n : ℕ}

private theorem boundedNumber_injective (width : ℕ) (hwidth : 0<width) :
    Function.Injective (fun z : ℕ × Fin width => z.1*width+z.2.val) := by
  intro a b hab
  dsimp only at hab
  have hd (z : ℕ × Fin width) : (z.1*width+z.2.val)/width=z.1 := by
    rw [Nat.mul_comm z.1 width,Nat.mul_add_div hwidth,Nat.div_eq_of_lt z.2.isLt,Nat.add_zero]
  have ha : a.1=b.1 := by rw [←hd a,←hd b,hab]
  apply Prod.ext ha
  apply Fin.ext
  rw [ha] at hab
  exact Nat.add_left_cancel hab

theorem local_column_mem_iff (w : (Fin m → D) → D) (hm : 2 ≤ m) (p : ℕ)
    (P : CSP.ScopedInstance (Fin n) D) (hclosed : ∀ x,IsSubuniverse w (P.domains x : Set D))
    (hne : P.NonemptyDomains) (raw : ScopedInstanceMachine.Data (D := D))
    (hraw : ScopedInstanceMachine.Represents P raw) (x : P.vars) (j : Fin (blockWidth w hm)) :
    x.val.val*blockWidth w hm+j.val∈columns w hm p raw ↔
      ∃ k : Fin (variableWitness w hm P hclosed hne x).dimension,
        k.val=j.val ∧ (variableWitness w hm P hclosed hne x).prime k=p := by
  constructor
  · intro hcol
    obtain ⟨⟨⟨y,k⟩,hk⟩,he⟩:=column_exists_slot w hm P hclosed hne p raw hraw hcol
    let a : ℕ × Fin (blockWidth w hm):=(y.val.val,⟨k.val,k.isLt.trans_le
      (dimension_le_blockWidth w hm (variableSubset w P hclosed hne y))⟩)
    have hp : a=(x.val.val,j) := boundedNumber_injective (blockWidth w hm) (blockWidth_pos w hm) he
    have hxy : y=x := Subtype.ext (Fin.ext (congrArg Prod.fst hp))
    subst y
    exact ⟨k,congrArg (fun z : ℕ × Fin (blockWidth w hm) => z.2.val) hp,hk⟩
  · rintro ⟨k,hk,hprime⟩
    have h:=column_mem_represents w hm p P raw hraw x.val x.property
      (variableSubset w P hclosed hne x) rfl k hprime
    simpa only [hk] using h

end ImpDichotomy.Complexity.ActiveLinearCoordinateMachine
