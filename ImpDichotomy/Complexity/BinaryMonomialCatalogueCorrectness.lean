import ImpDichotomy.Complexity.MachineBinaryMonomialCatalogue

namespace ImpDichotomy.Complexity.BinaryMonomialCatalogueMachine

open Algorithm MonomialMatrixMachine UniformMonomialEnumeration

local instance : IsTotal Word MonomialOrderMachine.Descending where
  total a b := by
    simp only [MonomialOrderMachine.Descending,MonomialOrderMachine.descending_eq_true]
    exact le_total _ _

local instance : IsTrans Word MonomialOrderMachine.Descending where
  trans a b c hab hbc := by
    simp only [MonomialOrderMachine.Descending,MonomialOrderMachine.descending_eq_true] at *
    exact le_trans hbc hab

theorem rawCodes_perm (n d : ℕ) : (rawCodes (n,d)).Perm ((finiteMonomials n d).map monomialData) := by
  by_cases hp : positive (n,d)=true
  · simp only [rawCodes,sanitize,hp,if_true,UniformMonomialRunMachine.codes_replicate]
    exact run_complete n d d le_rfl
  · have hzero : n=0 ∨ d=0 := by
      have h' : ¬(0<n ∧ 0<d) := by simpa only [positive,Bool.and_eq_true,decide_eq_true_eq] using hp
      omega
    have hraw : rawCodes (n,d)=[[]] := by
      simp only [rawCodes,sanitize,hp,Bool.false_eq_true,if_false,UniformMonomialRunMachine.codes_replicate,run]
    rw [hraw]
    apply List.perm_ext_iff_of_nodup (by simp)
      ((finiteMonomials_nodup n d).map monomialData_injective) |>.mpr
    intro w
    simp only [List.mem_singleton]
    constructor
    · rintro rfl
      obtain ⟨α,hα⟩ := (valid_iff_monomialData n d []).mp (by simp [Valid])
      exact List.mem_map.mpr ⟨α,finiteMonomials_complete n d α,hα⟩
    · intro hw
      obtain ⟨α,_,rfl⟩ := List.mem_map.mp hw
      have hv := (valid_iff_monomialData n d _).mpr ⟨α,rfl⟩
      rcases hzero with rfl|rfl
      · exact valid_zero_variables hv
      · exact valid_zero_degree hv

theorem sort_eq_ordered {n d : ℕ} (words : Catalogue)
    (hp : words.Perm ((finiteMonomials n d).map monomialData)) :
    words.insertionSort MonomialOrderMachine.Descending=
      (orderedMonomials (MonomialOrder.degLex (σ := Fin n)) d).map monomialData := by
  rw [orderedMonomials_data]
  let target := (finiteMonomials n d).map monomialData
  have hps : (words.insertionSort MonomialOrderMachine.Descending).Perm
      (target.insertionSort MonomialOrderMachine.Descending) :=
    (List.perm_insertionSort _ _).trans (hp.trans (List.perm_insertionSort _ _).symm)
  apply List.Perm.eq_of_sorted ?_ (List.sorted_insertionSort _ _) (List.sorted_insertionSort _ _) hps
  intro a b ha hb hab hba
  have hat : a∈target := (List.perm_insertionSort _ target).mem_iff.mp (hps.mem_iff.mp ha)
  have hbt : b∈target := (List.perm_insertionSort _ target).mem_iff.mp hb
  obtain ⟨α,_,rfl⟩ := List.mem_map.mp hat
  obtain ⟨β,_,rfl⟩ := List.mem_map.mp hbt
  apply congrArg monomialData
  apply Subtype.ext
  apply (MonomialOrder.degLex (σ := Fin n)).toSyn.injective
  exact le_antisymm ((monomialData_descending β α).mp hba) ((monomialData_descending α β).mp hab)

theorem codes_eq_ordered (n d : ℕ) : codes (n,d)=
    (orderedMonomials (MonomialOrder.degLex (σ := Fin n)) d).map monomialData :=
  sort_eq_ordered _ (rawCodes_perm n d)

theorem codes_ofFn (n d : ℕ) : codes (n,d)=List.ofFn
    (fun i => monomialData (orderedMonomialEquiv (MonomialOrder.degLex (σ := Fin n)) d i)) := by
  rw [codes_eq_ordered]
  change _=List.ofFn (fun i => monomialData ((orderedMonomials (MonomialOrder.degLex (σ := Fin n)) d).get i))
  simpa only [List.get_eq_getElem] using
    (List.ofFn_getElem_eq_map (orderedMonomials (MonomialOrder.degLex (σ := Fin n)) d) monomialData).symm

theorem codes_length (n d : ℕ) : (codes (n,d)).length=(n+d).choose d := by
  rw [codes_eq_ordered,List.length_map,orderedMonomials_length]

end ImpDichotomy.Complexity.BinaryMonomialCatalogueMachine
