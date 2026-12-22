import ImpDichotomy.CSP.AffineArityPowers

/-!
# Affine interpolation forced by essential-repair rows

Every assignment of operation slots to coordinate repairs gives an
actual original row. In group coordinates, the resulting equations
force constant increments when one slot moves between two coordinates.
WNU equates the singleton increments. This proves the arithmetic part
of the row-neighbor case of arXiv:1501.04597v2, Lemma 9.7.
-/

namespace ImpDichotomy.CSP.Relations

open scoped BigOperators

variable {I : Type} [Fintype I] [DecidableEq I]
variable {G : Type} [AddCommGroup G] {m : ℕ}

def partitionSlots (choice : Fin m → I) (i : I) : Finset (Fin m) :=
  Finset.univ.filter (fun slot => choice slot = i)

theorem two_coordinate_balance (x y : I → G) (i l : I) (hil : i ≠ l)
    (houtside : ∀ q,q ≠ i → q ≠ l → x q = y q)
    (hx : (∑ q,x q)=0) (hy : (∑ q,y q)=0) :
    x i-y i = y l-x l := by
  have hsum : (∑ q, (x q-y q))=0 := by
    rw [Finset.sum_sub_distrib,hx,hy,sub_self]
  have hpair : (∑ q ∈ ({i,l} : Finset I), (x q-y q))=∑ q, (x q-y q) := by
    apply Finset.sum_subset (by intro q _; exact Finset.mem_univ q)
    intro q _ hq
    have hqi : q ≠ i := by intro h; exact hq (by simp [h])
    have hql : q ≠ l := by intro h; exact hq (by simp [h])
    exact sub_eq_zero.mpr (houtside q hqi hql)
  rw [Finset.sum_pair hil,hsum] at hpair
  simpa only [neg_sub] using (eq_neg_iff_add_eq_zero.mpr hpair)

theorem partition_increment
    (value : I → Finset (Fin m) → G)
    (hpartition : ∀ choice : Fin m → I,
      (∑ q,value q (partitionSlots choice q))=0)
    (i j l : I) (hij : i ≠ j) (hil : i ≠ l) (hjl : j ≠ l)
    (s : Finset (Fin m)) (p : Fin m) (hp : p ∉ s) :
    value i (insert p s)-value i s = value l {p}-value l ∅ := by
  let before : Fin m → I := fun slot => if slot∈s then i else if slot=p then l else j
  let after : Fin m → I := fun slot => if slot∈insert p s then i else j
  have hbi : partitionSlots before i=s := by
    ext slot
    simp only [partitionSlots,Finset.mem_filter,Finset.mem_univ,true_and]
    by_cases hs : slot∈s <;> by_cases hsp : slot=p <;>
      simp [before,hs,hsp,hil.symm,hij.symm]
  have hai : partitionSlots after i=insert p s := by
    ext slot
    simp only [partitionSlots,Finset.mem_filter,Finset.mem_univ,true_and]
    dsimp only [after]
    split_ifs with hs
    · exact iff_of_true rfl hs
    · exact iff_of_false hij.symm hs
  have hbl : partitionSlots before l={p} := by
    ext slot
    simp only [partitionSlots,Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_singleton]
    by_cases hs : slot∈s
    · have hsp : slot ≠ p := by intro h; exact hp (h ▸ hs)
      simp [before,hs,hil,hsp]
    · by_cases hsp : slot=p <;> simp [before,hs,hsp,hjl,hp]
  have hal : partitionSlots after l=∅ := by
    ext slot
    simp only [partitionSlots,Finset.mem_filter,Finset.mem_univ,true_and,Finset.notMem_empty]
    dsimp only [after]
    split_ifs <;> simp only [hil,hjl]
  have hout : ∀ q,q ≠ i → q ≠ l →
      value q (partitionSlots after q)=value q (partitionSlots before q) := by
    intro q hqi hql
    congr 1
    ext slot
    simp only [partitionSlots,Finset.mem_filter,Finset.mem_univ,true_and]
    by_cases hs : slot∈s
    · simp [before,after,hs,hqi.symm]
    · by_cases hsp : slot=p <;>
        simp [before,after,hs,hsp,hp,hqi.symm,hql.symm]
  have h := two_coordinate_balance
    (fun q => value q (partitionSlots after q))
    (fun q => value q (partitionSlots before q)) i l hil hout
    (hpartition after) (hpartition before)
  simpa only [hai,hbi,hal,hbl] using h

theorem partition_interpolation
    (value : I → Finset (Fin m) → G)
    (hpartition : ∀ choice : Fin m → I,
      (∑ q,value q (partitionSlots choice q))=0)
    (hsingleton : ∀ q p r,value q {p}=value q {r})
    (i j l : I) (hij : i ≠ j) (hil : i ≠ l) (hjl : j ≠ l)
    (p : Fin m) (s : Finset (Fin m)) :
    value i s = value i ∅ + s.card • (value l {p}-value l ∅) := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert r s hr ih =>
      have hinc := partition_increment value hpartition i j l hij hil hjl s r hr
      rw [hsingleton l r p] at hinc
      have heq : value i (insert r s)=value i s+(value l {p}-value l ∅) := by
        have h := sub_eq_iff_eq_add.mp hinc
        simpa only [add_comm] using h
      rw [heq,ih,Finset.card_insert_of_notMem hr,add_nsmul,one_nsmul]
      abel

theorem partition_interpolation_of_arity_annihilator
    (value : I → Finset (Fin m) → G)
    (hpartition : ∀ choice : Fin m → I,
      (∑ q,value q (partitionSlots choice q))=0)
    (hsingleton : ∀ q p r,value q {p}=value q {r})
    (i j l : I) (hij : i ≠ j) (hil : i ≠ l) (hjl : j ≠ l)
    (p : Fin m) (horder : ∀ x : G,(m-1) • x=0)
    (s : Finset (Fin m)) :
    value i s = value i ∅ + s.card • (value i Finset.univ-value i ∅) := by
  have hm : 0 < m := lt_of_le_of_lt (Nat.zero_le p.val) p.isLt
  let c := value l {p}-value l ∅
  have hmc : m • c=c := by
    calc
      m • c = ((m-1)+1) • c := by rw [Nat.sub_add_cancel hm]
      _ = c := by rw [add_nsmul,horder,zero_add,one_nsmul]
  have hfull := partition_interpolation value hpartition hsingleton i j l hij hil hjl p Finset.univ
  simp only [Finset.card_univ,Fintype.card_fin] at hfull
  change value i Finset.univ=value i ∅+m • c at hfull
  rw [hmc] at hfull
  have hc : value i Finset.univ-value i ∅=c := by rw [hfull,add_sub_cancel_left]
  rw [hc]
  exact partition_interpolation value hpartition hsingleton i j l hij hil hjl p s

end ImpDichotomy.CSP.Relations
