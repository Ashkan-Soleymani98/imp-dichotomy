import ImpDichotomy.Complexity.MachineHomogeneousMonomial

/-! # Exact positive exponent patterns and multiplicities of factor words -/

namespace ImpDichotomy.Complexity.HomogeneousMonomialMachine

open Reduction.Homogeneous
open scoped BigOperators

theorem normalized_nodup (xs : List ℕ) : (FiniteSupportMachine.normalize xs).Nodup :=
  (List.perm_insertionSort (· ≤ ·) xs.dedup).nodup_iff.mpr (List.nodup_dedup xs)

theorem normalized_mem (xs : List ℕ) (a : ℕ) : a∈FiniteSupportMachine.normalize xs ↔ a∈xs := by
  simp [FiniteSupportMachine.normalize]

theorem normalized_toFinset (xs : List ℕ) : (FiniteSupportMachine.normalize xs).toFinset=xs.toFinset := by
  ext a
  simp only [List.mem_toFinset,normalized_mem]

theorem normalized_length_le (xs : List ℕ) : (FiniteSupportMachine.normalize xs).length≤xs.length := by
  simpa only [FiniteSupportMachine.normalize,List.length_insertionSort] using (List.dedup_sublist xs).length_le

theorem sum_scope_counts (xs : List ℕ) :
    (∑ i : Fin (FiniteSupportMachine.normalize xs).length,xs.count ((FiniteSupportMachine.normalize xs).get i))=xs.length := by
  calc
    _=(List.ofFn (fun i : Fin (FiniteSupportMachine.normalize xs).length => xs.count ((FiniteSupportMachine.normalize xs).get i))).sum := List.sum_ofFn.symm
    _=((FiniteSupportMachine.normalize xs).map (fun a => xs.count a)).sum :=
      congrArg List.sum (by simpa only [List.get_eq_getElem] using
        List.ofFn_getElem_eq_map (FiniteSupportMachine.normalize xs) (fun a => xs.count a))
    _=∑ a∈(FiniteSupportMachine.normalize xs).toFinset,xs.count a := (List.sum_toFinset _ (normalized_nodup xs)).symm
    _=xs.length := by rw [normalized_toFinset];exact List.sum_toFinset_count_eq_length xs

noncomputable def factorShape (d : ℕ) (xs : List ℕ) (hne : xs≠[]) (hdegree : xs.length≤d) : MonomialShape d := by
  let scope:=FiniteSupportMachine.normalize xs
  have hcard : scope.length≤d:=(normalized_length_le xs).trans hdegree
  have hnonempty : scope≠[] := by
    intro hs
    have ht:=normalized_toFinset xs
    change scope.toFinset=xs.toFinset at ht
    rw [hs] at ht
    have hx : xs=[]:=by
      apply List.eq_nil_iff_forall_not_mem.mpr
      intro a ha
      have hm : a∈scope:=(normalized_mem xs a).mpr ha
      simpa only [hs,List.not_mem_nil] using hm
    exact hne hx
  have hpos : 0<scope.length:=List.length_pos_iff.mpr hnonempty
  let powers (i : Fin scope.length) : Fin (d+1) :=
    ⟨xs.count (scope.get i),Nat.lt_succ_of_le (List.count_le_length.trans hdegree)⟩
  refine ⟨⟨⟨scope.length,Nat.lt_succ_of_le hcard⟩,powers⟩,hpos,?_,?_⟩
  · intro i
    exact List.count_pos_iff.mpr ((normalized_mem xs _).mp (List.get_mem scope i))
  · exact (sum_scope_counts xs).le.trans hdegree

theorem factorShape_word (d : ℕ) (xs : List ℕ) (hne : xs≠[]) (hdegree : xs.length≤d) :
    shapeWord (factorShape d xs hne hdegree)=counts xs := by
  change List.ofFn (fun i : Fin (FiniteSupportMachine.normalize xs).length => xs.count ((FiniteSupportMachine.normalize xs).get i))=_
  simp only [counts,NatCountMachine.count_eq]
  simpa only [List.get_eq_getElem] using List.ofFn_getElem_eq_map (FiniteSupportMachine.normalize xs) (fun a => xs.count a)

theorem shape_of_bounded_nonempty (d : ℕ) (xs : List ℕ) (hne : xs≠[]) (hdegree : xs.length≤d) :
    shape d xs=some (factorShape d xs hne hdegree) := by
  rw [shape,←factorShape_word d xs hne hdegree,lookupShape_word]

theorem describe_of_bounded_nonempty (d : ℕ) (xs : List ℕ) (hne : xs≠[]) (hdegree : xs.length≤d) :
    describe d xs=(some (factorShape d xs hne hdegree),FiniteSupportMachine.normalize xs) := by
  rw [describe,shape_of_bounded_nonempty d xs hne hdegree]

theorem factorShape_value (d : ℕ) (xs : List ℕ) (hne : xs≠[]) (hdegree : xs.length≤d) (φ : ℕ → ℚ) :
    (factorShape d xs hne hdegree).value (fun i => φ ((FiniteSupportMachine.normalize xs).get i))=(xs.map φ).prod := by
  change (∏ i : Fin (FiniteSupportMachine.normalize xs).length,φ ((FiniteSupportMachine.normalize xs).get i)^xs.count ((FiniteSupportMachine.normalize xs).get i))=_
  calc
    _=(List.ofFn (fun i : Fin (FiniteSupportMachine.normalize xs).length => φ ((FiniteSupportMachine.normalize xs).get i)^xs.count ((FiniteSupportMachine.normalize xs).get i))).prod := List.prod_ofFn.symm
    _=((FiniteSupportMachine.normalize xs).map (fun a => φ a^xs.count a)).prod := congrArg List.prod (by
      simpa only [List.get_eq_getElem] using List.ofFn_getElem_eq_map (FiniteSupportMachine.normalize xs) (fun a => φ a^xs.count a))
    _=∏ a∈(FiniteSupportMachine.normalize xs).toFinset,φ a^xs.count a := (List.prod_toFinset _ (normalized_nodup xs)).symm
    _=(xs.map φ).prod := by rw [normalized_toFinset];exact (Finset.prod_list_map_count xs φ).symm

theorem factorScope_injective (xs : List ℕ) : Function.Injective (FiniteSupportMachine.normalize xs).get :=
  List.nodup_iff_injective_get.mp (normalized_nodup xs)

end ImpDichotomy.Complexity.HomogeneousMonomialMachine
