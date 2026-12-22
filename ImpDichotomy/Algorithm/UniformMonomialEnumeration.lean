import ImpDichotomy.Algorithm.FiniteMonomialIndices
import ImpDichotomy.Complexity.MachineFixedTuples

/-! # Output-sensitive monomial closure

Each round adjoins one variable to already generated sorted words. Unlike
tuple enumeration, only distinct monomials survive a round. Its catalogue
therefore never contains more than binomial(n+d,d) entries.
-/

namespace ImpDichotomy.Algorithm.UniformMonomialEnumeration

def next (alphabet : List ℕ) (d : ℕ) (words : List (List ℕ)) : List (List ℕ) :=
  ((words ++ alphabet.flatMap (fun a => words.map (fun w => (a::w).insertionSort (· ≤ ·)))).filter
    (fun w => decide (w.length≤d))).dedup

def run (alphabet : List ℕ) (d : ℕ) : ℕ → List (List ℕ)
  | 0 => [[]]
  | k+1 => next alphabet d (run alphabet d k)

def Valid (n d : ℕ) (w : List ℕ) : Prop :=
  w.Sorted (· ≤ ·) ∧ (∀ a∈w,a<n) ∧ w.length≤d

theorem next_nodup (alphabet : List ℕ) (d : ℕ) (words : List (List ℕ)) :
    (next alphabet d words).Nodup := List.nodup_dedup _

theorem run_nodup (alphabet : List ℕ) (d k : ℕ) : (run alphabet d k).Nodup := by
  cases k with
  | zero => simp [run]
  | succ k => exact next_nodup _ _ _

theorem mem_next_iff (alphabet : List ℕ) (d : ℕ) (words : List (List ℕ)) (w : List ℕ) :
    w∈next alphabet d words ↔ w.length≤d ∧
      (w∈words ∨ ∃a∈alphabet,∃v∈words,w=(a::v).insertionSort (· ≤ ·)) := by
  simp only [next,List.mem_dedup,List.mem_filter,decide_eq_true_eq,List.mem_append,
    List.mem_flatMap,List.mem_map]
  constructor
  · rintro ⟨hw,hd⟩
    refine ⟨hd,?_⟩
    rcases hw with hw|⟨a,ha,v,hv,he⟩
    · exact Or.inl hw
    · exact Or.inr ⟨a,ha,v,hv,he.symm⟩
  · rintro ⟨hd,hw⟩
    refine ⟨?_,hd⟩
    rcases hw with hw|⟨a,ha,v,hv,he⟩
    · exact Or.inl hw
    · exact Or.inr ⟨a,ha,v,hv,he.symm⟩

theorem mem_run_iff (n d k : ℕ) (w : List ℕ) :
    w∈run (List.range n) d k ↔ Valid n d w ∧ w.length≤k := by
  induction k generalizing w with
  | zero =>
    simp only [run,List.mem_singleton,Valid,Nat.le_zero]
    constructor
    · rintro rfl
      simp
    · rintro ⟨_,hlen⟩
      exact List.length_eq_zero_iff.mp hlen
  | succ k ih =>
    rw [run,mem_next_iff]
    constructor
    · rintro ⟨hd,hw⟩
      rcases hw with hw|⟨a,ha,v,hv,rfl⟩
      · obtain ⟨hvalid,hk⟩:=ih w |>.mp hw
        exact ⟨hvalid,Nat.le_succ_of_le hk⟩
      · obtain ⟨hvsort,hvbound,hvd⟩:=((ih v).mp hv).1
        have hlen := ((ih v).mp hv).2
        refine ⟨⟨List.sorted_insertionSort _ _,?_,hd⟩,?_⟩
        · intro b hb
          have hmem : b∈a::v := (List.perm_insertionSort (· ≤ ·) (a::v)).mem_iff.mp hb
          rcases List.mem_cons.mp hmem with rfl|hb
          · exact List.mem_range.mp ha
          · exact hvbound b hb
        · simpa only [List.length_insertionSort,List.length_cons] using Nat.succ_le_succ hlen
    · rintro ⟨⟨hwsort,hwbound,hwd⟩,hwk⟩
      refine ⟨hwd,?_⟩
      by_cases hk : w.length≤k
      · exact Or.inl ((ih w).mpr ⟨⟨hwsort,hwbound,hwd⟩,hk⟩)
      · cases w with
        | nil => simp at hk
        | cons a v =>
          refine Or.inr ⟨a,List.mem_range.mpr (hwbound a List.mem_cons_self),v,?_,?_⟩
          · apply (ih v).mpr
            exact ⟨⟨hwsort.tail,fun b hb => hwbound b (List.mem_cons_of_mem a hb),by
              simp only [List.length_cons] at hwd; omega⟩,by
                simp only [List.length_cons] at hwk; omega⟩
          · exact hwsort.insertionSort_eq.symm

theorem valid_iff_monomialData (n d : ℕ) (w : List ℕ) :
    Valid n d w ↔ ∃α : BoundedMonomial (Fin n) d,monomialData α=w := by
  constructor
  · rintro ⟨hsort,hbound,hd⟩
    let a : Fin w.length → Fin n := fun i => ⟨w.get i,hbound _ (List.get_mem _ _)⟩
    refine ⟨tupleMonomial a hd,?_⟩
    rw [tupleMonomial_data]
    have hword : List.ofFn (fun i => (a i).val)=w := by
      simpa only [a,List.get_eq_getElem] using List.ofFn_getElem w
    rw [hword,hsort.insertionSort_eq]
  · rintro ⟨α,rfl⟩
    refine ⟨?_,?_,monomialData_length α⟩
    · have hsort := Multiset.sort_sorted (· ≤ ·) α.val.toMultiset
      exact hsort.map Fin.val (fun _ _ h => h)
    · intro a ha
      obtain ⟨i,_,rfl⟩ := List.mem_map.mp ha
      exact i.isLt

theorem run_subset (n d k : ℕ) :
    run (List.range n) d k ⊆ (finiteMonomials n d).map monomialData := by
  intro w hw
  obtain ⟨α,hα⟩ := (valid_iff_monomialData n d w).mp ((mem_run_iff n d k w).mp hw).1
  exact List.mem_map.mpr ⟨α,finiteMonomials_complete n d α,hα⟩

theorem run_length_le (n d k : ℕ) : (run (List.range n) d k).length≤(n+d).choose d := by
  have hsub : (run (List.range n) d k).toFinset ⊆
      ((finiteMonomials n d).map monomialData).toFinset := by
    intro w hw
    exact List.mem_toFinset.mpr (run_subset n d k (List.mem_toFinset.mp hw))
  have hcard := Finset.card_le_card hsub
  rw [List.toFinset_card_of_nodup (run_nodup _ _ _),
    List.toFinset_card_of_nodup ((finiteMonomials_nodup n d).map monomialData_injective),
    List.length_map,finiteMonomials_length] at hcard
  exact hcard

theorem run_complete (n d k : ℕ) (hk : d≤k) :
    (run (List.range n) d k).Perm ((finiteMonomials n d).map monomialData) := by
  apply List.perm_ext_iff_of_nodup (run_nodup _ _ _)
    ((finiteMonomials_nodup n d).map monomialData_injective) |>.mpr
  intro w
  constructor
  · intro hw; exact run_subset n d k hw
  · intro hw
    obtain ⟨α,_,rfl⟩ := List.mem_map.mp hw
    exact (mem_run_iff n d k _).mpr
      ⟨(valid_iff_monomialData n d _).mpr ⟨α,rfl⟩,(monomialData_length α).trans hk⟩

theorem valid_zero_variables {d : ℕ} {w : List ℕ} (h : Valid 0 d w) : w=[] := by
  cases w with
  | nil => rfl
  | cons a w => have ha:=h.2.1 a List.mem_cons_self; omega

theorem valid_zero_degree {n : ℕ} {w : List ℕ} (h : Valid n 0 w) : w=[] :=
  List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero h.2.2)

theorem run_complete_of_bound (n d k : ℕ) (hk : ∀w,Valid n d w → w.length≤k) :
    (run (List.range n) d k).Perm ((finiteMonomials n d).map monomialData) := by
  apply List.perm_ext_iff_of_nodup (run_nodup _ _ _)
    ((finiteMonomials_nodup n d).map monomialData_injective) |>.mpr
  intro w
  rw [mem_run_iff]
  constructor
  · rintro ⟨hv,_⟩
    obtain ⟨α,rfl⟩:=(valid_iff_monomialData n d w).mp hv
    exact List.mem_map.mpr ⟨α,finiteMonomials_complete n d α,rfl⟩
  · intro hw
    obtain ⟨α,_,rfl⟩ := List.mem_map.mp hw
    have hv := (valid_iff_monomialData n d _).mpr ⟨α,rfl⟩
    exact ⟨hv,hk _ hv⟩

end ImpDichotomy.Algorithm.UniformMonomialEnumeration
