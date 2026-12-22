import ImpDichotomy.Complexity.LinearEquationProgram

/-! # The fixed finite prime palette and distinct emitted column names -/

namespace ImpDichotomy.Complexity.LinearEquationDictionary

open Algorithm Algebra CSP LinearKernelWitnessCatalogue IndexedPrimeEquationMachine CSP.HeterogeneousAffine

variable {D : Type} [Fintype D] [DecidableEq D] {m n R : ℕ}

noncomputable def primePalette (w : (Fin m → D) → D) (hm : 2 ≤ m) : Finset ℕ :=
  insert 2 (Finset.univ.biUnion (fun S : GoodSubset w => Finset.univ.image (witness w hm S).prime))

theorem primePalette_primes (w : (Fin m → D) → D) (hm : 2 ≤ m) {p : ℕ}
    (hp : p∈primePalette w hm) : p.Prime := by
  classical
  rcases Finset.mem_insert.mp hp with rfl|hp
  · decide
  · obtain ⟨S,_,hp⟩:=Finset.mem_biUnion.mp hp
    obtain ⟨i,_,rfl⟩:=Finset.mem_image.mp hp
    exact (witness w hm S).isPrime i

theorem recipe_prime_mem (w : (Fin m → D) → D) (hm : 2 ≤ m) (T : GoodTemplate w R)
    (r : EquationRecipe) (hr : r∈recipes w hm T) : r.1∈primePalette w hm := by
  classical
  obtain ⟨e,_,rfl⟩:=List.mem_map.mp hr
  cases e with
  | none => exact Finset.mem_insert_self _ _
  | some e =>
    rcases e with ⟨i,c,b⟩
    apply Finset.mem_insert_of_mem
    apply Finset.mem_biUnion.mpr
    let W:=fun j => witness w hm (T.2.1 j)
    exact ⟨T.2.1 ((coordinateEquiv W).symm i).1,Finset.mem_univ _,
      Finset.mem_image.mpr ⟨((coordinateEquiv W).symm i).2,Finset.mem_univ _,rfl⟩⟩

theorem dictionary_prime_mem (w : (Fin m → D) → D) (hm : 2 ≤ m)
    (key : LinearEquationTemplateMachine.Template D R) (r : EquationRecipe)
    (hr : r∈dictionary w hm key) : r.1∈primePalette w hm := by
  classical
  unfold dictionary at hr
  split_ifs at hr with h
  · exact recipe_prime_mem w hm h.choose r hr
  · have he : r=falseRecipe := List.mem_singleton.mp hr
    subst r
    exact Finset.mem_insert_self _ _

theorem program_primes (w : (Fin m → D) → D) (hm : 2 ≤ m)
    (raw : ScopedInstanceMachine.Data (D := D)) (e : Equation) (he : e∈(program w hm R raw).2.2) :
    e.1∈primePalette w hm := by
  simp only [program,LinearEquationTemplateMachine.write,IndexedPrimeEquationMachine.write,
    LinearEquationTemplateMachine.prepare,List.flatMap_map] at he
  obtain ⟨c,hc,he⟩:=List.mem_flatMap.mp he
  obtain ⟨r,hr,rfl⟩:=List.mem_map.mp he
  exact dictionary_prime_mem w hm _ r hr

private theorem columnPair_injective (width : ℕ) (hwidth : 0 < width) :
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

theorem blockColumns_nodup (width : ℕ) (hwidth : 0 < width) (xs : List ℕ) (hn : xs.Nodup) :
    (xs.flatMap (columns width)).Nodup := by
  have hmap : xs.flatMap (columns width)=
      (xs.product (List.finRange width)).map (fun pair => pair.1*width+pair.2.val) := by
    simp only [List.product,List.map_flatMap,List.map_map,Function.comp_def]
    apply congrArg (fun f => xs.flatMap f)
    funext x
    unfold columns
    rw [←List.map_coe_finRange width,List.map_map]
    rfl
  rw [hmap]
  exact (hn.product (List.nodup_finRange width)).map (columnPair_injective width hwidth)

theorem program_columns_nodup (w : (Fin m → D) → D) (hm : 2 ≤ m)
    (P : CSP.ScopedInstance (Fin n) D) (raw : ScopedInstanceMachine.Data (D := D))
    (hraw : ScopedInstanceMachine.Represents P raw) : (program w hm R raw).2.1.Nodup := by
  apply blockColumns_nodup (blockWidth w hm) (blockWidth_pos w hm) raw.1
  rw [hraw.1]
  exact (finiteScopeEnumeration_nodup P.vars).map (fun x y h => Subtype.ext (Fin.ext h))

end ImpDichotomy.Complexity.LinearEquationDictionary
