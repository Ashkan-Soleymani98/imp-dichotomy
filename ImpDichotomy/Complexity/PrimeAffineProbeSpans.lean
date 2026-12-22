import ImpDichotomy.Complexity.LinearProbeCoordinateIdentities

/-! # Actual natural direction words span the exact affine solution set -/

namespace ImpDichotomy.Complexity.PrimeAffineOutputMachine

open CSP.FiniteFieldColumnElimination FiniteFieldPinMachine LinearSolutionImage

variable (p : ℕ) [Fact p.Prime] {n : ℕ}

def directionWords (basis : List (ℕ × List ℕ)) : Set (Fin n → ZMod p) :=
  {v | ∃ row∈basis,v=wordVector p n row.2}

theorem wordVector_of_map_ofFn (word : List ℕ) (x : Fin n → ZMod p)
    (hword : word.map Nat.cast=List.ofFn x) : wordVector p n word=x := by
  funext i
  have h:=congrArg (fun xs : List (ZMod p) => (xs[i.val]?).getD 0) hword
  dsimp only at h
  rw [List.getElem?_map,List.getElem?_ofFn,dif_pos i.isLt] at h
  change ((word[i.val]?.getD 0 : ℕ) : ZMod p)=x i
  cases hw : word[i.val]? with
  | none => simpa only [hw,Option.map_none,Option.getD_none,Nat.cast_zero] using h
  | some a => simpa only [hw,Option.map_some,Option.getD_some] using h

theorem actual_affine_span {rows : List (Equation (ZMod p) n)} (result : NaturalOutput)
    (hspec : FiniteFieldBasisMachine.AffineOutputSpec rows (decodeOutput p result))
    (hflag : result.1.1=true) :
    solutionSet rows={y | y-wordVector p n result.1.2∈
      Submodule.span (ZMod p) (directionWords p result.2)} := by
  obtain ⟨indices,directions,hout,hn,hli,hspan,hcount,hfeas,hpoint⟩:=hspec
  obtain ⟨x,hx,hsolutions⟩:=hpoint hflag
  have hxword : wordVector p n result.1.2=x:=wordVector_of_map_ofFn p _ x (congrArg Prod.snd hx)
  have hset : directionWords p result.2=Set.range (fun i : Fin indices.length => directions (indices.get i)) := by
    ext v
    constructor
    · rintro ⟨row,hrow,rfl⟩
      have hr : (row.1,row.2.map (fun a : ℕ => (a : ZMod p)))∈(decodeOutput p result).2 :=
        List.mem_map.mpr ⟨row,hrow,rfl⟩
      rw [hout] at hr
      obtain ⟨j,hj,he⟩:=List.mem_map.mp hr
      obtain ⟨i,hi⟩:=List.mem_iff_get.mp hj
      refine ⟨i,?_⟩
      dsimp only
      rw [hi]
      exact (wordVector_of_map_ofFn p row.2 (directions j) (congrArg Prod.snd he).symm).symm
    · rintro ⟨i,rfl⟩
      have hr : ((indices.get i).val,List.ofFn (directions (indices.get i)))∈(decodeOutput p result).2 := by
        rw [hout]
        exact List.mem_map.mpr ⟨indices.get i,List.get_mem indices i,rfl⟩
      obtain ⟨row,hrow,he⟩:=List.mem_map.mp hr
      exact ⟨row,hrow,(wordVector_of_map_ofFn p row.2 _ (congrArg Prod.snd he)).symm⟩
  rw [hxword,hset]
  exact hsolutions

end ImpDichotomy.Complexity.PrimeAffineOutputMachine
