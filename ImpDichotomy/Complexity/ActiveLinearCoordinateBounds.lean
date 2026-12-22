import ImpDichotomy.Complexity.MachineActiveLinearCoordinates

/-! # Distinct active names, output size, and actual source-coordinate membership -/

namespace ImpDichotomy.Complexity.ActiveLinearCoordinateMachine

open Algorithm Algebra LinearKernelWitnessCatalogue

variable {D : Type} [Fintype D] [DecidableEq D] {m n : ℕ}

theorem localCoordinates_length_le (w : (Fin m → D) → D) (hm : 2 ≤ m) (p : ℕ) (S : Finset D) :
    (localCoordinates w hm p S).length≤blockWidth w hm := by
  classical
  unfold localCoordinates
  split_ifs with h
  · have hf : ((List.finRange (witness w hm ⟨S,h⟩).dimension).filter
        (fun j => decide ((witness w hm ⟨S,h⟩).prime j=p))).length≤(witness w hm ⟨S,h⟩).dimension := by
      simpa only [List.length_finRange] using
        List.length_filter_le (fun j : Fin (witness w hm ⟨S,h⟩).dimension => decide ((witness w hm ⟨S,h⟩).prime j=p))
          (List.finRange (witness w hm ⟨S,h⟩).dimension)
    simpa only [List.length_map] using hf.trans (dimension_le_blockWidth w hm ⟨S,h⟩)
  · simp

private theorem globalIndex_injective (width : ℕ) (hwidth : 0 < width) :
    Function.Injective (fun x : ℕ × Fin width => x.1*width+x.2.val) := by
  intro a b hab
  dsimp only at hab
  have hd (x : ℕ × Fin width) : (x.1*width+x.2.val)/width=x.1 := by
    rw [Nat.mul_comm x.1 width,Nat.mul_add_div hwidth,Nat.div_eq_of_lt x.2.isLt,Nat.add_zero]
  have hfst : a.1=b.1 := by rw [←hd a,←hd b,hab]
  apply Prod.ext hfst
  apply Fin.ext
  rw [hfst] at hab
  exact Nat.add_left_cancel hab

theorem columns_nodup (w : (Fin m → D) → D) (hm : 2 ≤ m) (p : ℕ)
    (raw : ScopedInstanceMachine.Data (D := D)) (hvars : raw.1.Nodup) : (columns w hm p raw).Nodup := by
  apply List.nodup_flatMap.mpr
  constructor
  · intro x hx
    exact (localCoordinates_nodup w hm p _).map (fun i j h => Nat.add_left_cancel h)
  · apply hvars.imp
    intro x y hxy
    apply List.disjoint_left.mpr
    intro col hx hy
    obtain ⟨i,hi,hix⟩:=List.mem_map.mp hx
    obtain ⟨j,hj,hjy⟩:=List.mem_map.mp hy
    let a : ℕ × Fin (blockWidth w hm):=⟨x,⟨i,localCoordinates_lt w hm p _ hi⟩⟩
    let b : ℕ × Fin (blockWidth w hm):=⟨y,⟨j,localCoordinates_lt w hm p _ hj⟩⟩
    have hab : a=b := globalIndex_injective (blockWidth w hm) (blockWidth_pos w hm) (hix.trans hjy.symm)
    exact hxy (congrArg Prod.fst hab)

theorem columns_length_le (w : (Fin m → D) → D) (hm : 2 ≤ m) (p : ℕ)
    (raw : ScopedInstanceMachine.Data (D := D)) : (columns w hm p raw).length≤raw.1.length*blockWidth w hm := by
  rw [columns,List.length_flatMap]
  calc
    _≤(raw.1.map (fun _ => blockWidth w hm)).sum := by
      apply List.sum_le_sum
      intro x hx
      simpa only [entry,IndexShiftMachine.indices,List.length_map] using
        localCoordinates_length_le w hm p (DomainTableMachine.lookup (x,raw.2.1))
    _=_ := by simp [List.map_const',List.sum_replicate,Nat.mul_comm]

theorem columns_nodup_represents (w : (Fin m → D) → D) (hm : 2 ≤ m) (p : ℕ)
    (P : CSP.ScopedInstance (Fin n) D) (raw : ScopedInstanceMachine.Data (D := D))
    (hraw : ScopedInstanceMachine.Represents P raw) : (columns w hm p raw).Nodup := by
  apply columns_nodup
  rw [hraw.1]
  exact (finiteScopeEnumeration_nodup P.vars).map (fun x y h => Subtype.ext (Fin.ext h))

theorem column_mem_represents (w : (Fin m → D) → D) (hm : 2 ≤ m) (p : ℕ)
    (P : CSP.ScopedInstance (Fin n) D) (raw : ScopedInstanceMachine.Data (D := D))
    (hraw : ScopedInstanceMachine.Represents P raw) (x : Fin n) (hx : x∈P.vars)
    (S : GoodSubset w) (hS : S.val=P.domains x) (j : Fin (witness w hm S).dimension)
    (hj : (witness w hm S).prime j=p) : x.val*blockWidth w hm+j.val∈columns w hm p raw := by
  apply List.mem_flatMap.mpr
  refine ⟨x.val,?_,?_⟩
  · rw [hraw.1]
    exact List.mem_map.mpr ⟨⟨x,hx⟩,finiteScopeEnumeration_complete _ _,rfl⟩
  · apply mem_entry
    rw [hraw.2.1,DomainTableMachine.lookup_ofFn,←hS]
    exact localCoordinates_mem w hm p S j hj

end ImpDichotomy.Complexity.ActiveLinearCoordinateMachine
