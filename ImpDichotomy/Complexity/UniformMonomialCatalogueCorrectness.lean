import ImpDichotomy.Complexity.MachineUniformMonomialCatalogue
import ImpDichotomy.Complexity.MachineGrlexCatalogue

namespace ImpDichotomy.Complexity.UniformMonomialCatalogueMachine

open Turing Computability Algorithm MonomialMatrixMachine
open UniformMonomialEnumeration

theorem word_size_le (w : Word) (N : ℕ) (hb : ∀a∈w,a≤N) :
    (wordEncoding.encode w).length≤w.length*(N+1) := by
  induction w with
  | nil => change 0≤0*(N+1); simp only [Nat.zero_mul,Nat.le_refl]
  | cons a w ih =>
    have ha : (encodeNat a).length≤N := by
      rw [PrefixCodec.encodeNat_length]
      exact (Nat.size_le.mpr Nat.lt_two_pow_self).trans (hb a List.mem_cons_self)
    have ht := ih (fun b h => hb b (List.mem_cons_of_mem a h))
    change (FoldMachine.encodeList finEncodingNatBool w).length≤_ at ht
    change (FoldMachine.encodeList finEncodingNatBool (a::w)).length≤_
    simp only [FoldMachine.encodeList_cons,List.length_append,List.length_map,List.length_cons]
    change (encodeNat a).length+(_+1)≤(w.length+1)*(N+1)
    nlinarith

theorem catalogue_size_le (words : Catalogue) (N A : ℕ)
    (hc : words.length≤N) (hw : ∀w∈words,(wordEncoding.encode w).length≤A) :
    (catalogueEncoding.encode words).length≤N*(A+1) := by
  have h : (catalogueEncoding.encode words).length≤words.length*(A+1) := by
    induction words with
    | nil => change 0≤0*(A+1); simp only [Nat.zero_mul,Nat.le_refl]
    | cons w words ih =>
      have ht := ih (by simp only [List.length_cons] at hc; omega) (fun v hv => hw v (List.mem_cons_of_mem w hv))
      change (FoldMachine.encodeList wordEncoding words).length≤_ at ht
      have hh := hw w List.mem_cons_self
      change (FoldMachine.encodeList wordEncoding (w::words)).length≤_
      simp only [FoldMachine.encodeList_cons,List.length_append,List.length_map,List.length_cons]
      nlinarith
  exact h.trans (Nat.mul_le_mul_right _ hc)

theorem run_size_le (n d M k : ℕ) (hn : n≤M) (hk : k≤M)
    (hcount : (n+d).choose d≤M) :
    (catalogueEncoding.encode (run (List.range n) d k)).length≤(M+1)^4 := by
  have hc := (run_length_le n d k).trans hcount
  have hw (w : Word) (h : w∈run (List.range n) d k) :
      (wordEncoding.encode w).length≤M*(M+1) := by
    obtain ⟨⟨_,hb,_⟩,hlen⟩ := (mem_run_iff n d k w).mp h
    exact (word_size_le w M (fun a ha => (hb a ha).le.trans hn)).trans
      (Nat.mul_le_mul_right _ (hlen.trans hk))
  have h := catalogue_size_le _ M (M*(M+1)) hc hw
  exact h.trans (by nlinarith [Nat.zero_le (M^4),Nat.zero_le (M^3),Nat.zero_le (M^2)])

theorem context_size_budget (budget : Budget) (alphabet : Word) (d : ℕ) :
    budget.length≤(contextEncoding.encode (budget,(alphabet,d))).length := by
  have h := FoldMachine.length_le_encodeList_length (singletonEncoding Unit) budget
  simp only [contextEncoding,ProductMachine.encoding_length,UnitVectorMachine.columnsEncoding,
    RowReductionMachine.columnsEncoding,FoldMachine.listEncoding] at *
  omega

theorem guarded_run (budget : Budget) (n d : ℕ)
    (hn : n≤budget.length) (hc : (n+d).choose d≤budget.length) :
    ∀ k≤budget.length,
      FoldMachine.fold step (List.replicate k ()) ((budget,(List.range n,d)),[[]])=
        ((budget,(List.range n,d)),run (List.range n) d k) := by
  intro k hk
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [List.replicate_succ',FoldMachine.fold_append,ih (by omega)]
    simp only [FoldMachine.fold_cons,FoldMachine.fold_nil]
    have hs := run_size_le n d budget.length (k+1) hn hk hc
    have hb := context_size_budget budget (List.range n) d
    have hp : (budget.length+1)^4≤((contextEncoding.encode (budget,(List.range n,d))).length+1)^6 := by
      calc
        _ ≤ ((contextEncoding.encode (budget,(List.range n,d))).length+1)^4 := by gcongr
        _ ≤ _ := Nat.pow_le_pow_right (by omega) (by decide)
    have hguard : (catalogueEncoding.encode (next ((budget,(List.range n,d)),run (List.range n) d k))).length≤
        ((contextEncoding.encode (budget,(List.range n,d))).length+1)^6 := hs.trans hp
    change (catalogueEncoding.encode (UniformMonomialEnumeration.next (List.range n) d (run (List.range n) d k))).length≤_ at hguard
    simp only [step,next,if_pos hguard,run]

theorem n_le_binomial {n d : ℕ} (hd : 0<d) : n≤(n+d).choose d := by
  have h := Nat.choose_le_choose n (by omega : n+1≤n+d)
  rw [Nat.choose_succ_self_right,Nat.choose_symm_add] at h
  omega

theorem d_le_binomial {n d : ℕ} (hn : 0<n) : d≤(n+d).choose d := by
  have h := Nat.choose_le_choose d (by omega : d+1≤n+d)
  rw [Nat.choose_succ_self_right] at h
  omega

theorem codes_eq_run (n d : ℕ) :
    codes (List.replicate ((n+d).choose d) (),(n,d))=
      run (List.range (min n ((n+d).choose d))) d ((n+d).choose d) := by
  let M := (n+d).choose d
  have halpha : (UnitVectorMachine.indices (List.replicate M ())).take n=List.range (min n M) := by
    rw [UnitVectorMachine.indices_replicate,List.map_coe_finRange,List.take_range]
  have hc : (min n M+d).choose d≤M := Nat.choose_le_choose d (Nat.add_le_add_right (min_le_left _ _) _)
  rw [codes,setup,halpha]
  exact congrArg Prod.snd (guarded_run (List.replicate M ()) (min n M) d (by simp) (by simpa using hc) M (by simp))

theorem codes_perm (n d : ℕ) :
    (codes (List.replicate ((n+d).choose d) (),(n,d))).Perm
      ((finiteMonomials n d).map monomialData) := by
  rw [codes_eq_run]
  by_cases hn : n=0
  · subst n
    simp only [Nat.zero_min]
    apply run_complete_of_bound
    intro w hw
    rw [valid_zero_variables hw]
    exact Nat.zero_le _
  · by_cases hd : d=0
    · subst d
      apply List.perm_ext_iff_of_nodup (run_nodup _ _ _)
        ((finiteMonomials_nodup n 0).map monomialData_injective) |>.mpr
      intro w
      rw [mem_run_iff]
      constructor
      · rintro ⟨hv,_⟩
        rw [valid_zero_degree hv]
        obtain ⟨α,hα⟩ := (valid_iff_monomialData n 0 []).mp (by simp [Valid])
        exact List.mem_map.mpr ⟨α,finiteMonomials_complete n 0 α,hα⟩
      · intro hw
        obtain ⟨α,_,rfl⟩ := List.mem_map.mp hw
        have hv := (valid_iff_monomialData n 0 _).mpr ⟨α,rfl⟩
        rw [valid_zero_degree hv]
        simp [Valid]
    · rw [min_eq_left (n_le_binomial (by omega : 0<d))]
      exact run_complete n d _ (d_le_binomial (by omega))

end ImpDichotomy.Complexity.UniformMonomialCatalogueMachine
