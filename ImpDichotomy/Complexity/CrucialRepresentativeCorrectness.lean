import ImpDichotomy.Complexity.MachineCrucialRepresentatives
import ImpDichotomy.Complexity.CrucialIterationPreorder
import ImpDichotomy.CSP.CrucialFirstRepresentatives

/-! # Exact first-minimal class extraction by the binary writer -/

namespace ImpDichotomy.Complexity.CrucialRepresentativeMachine

open CrucialMaskMachine CSP.Relations

variable {D : Type} [Fintype D] [DecidableEq D] {N : ℕ}

theorem earlier_eq_true_iff (domains : List (Finset D)) (pool : Fin N→Clause (D := D))
    (flags : Fin N→Bool) (i : Fin N) :
    ((pack flags pool).take i.val).any (fun other=>equivalentEnabled (other,(pool i,domains)))=true ↔
      ∃j : Fin N,j.val < i.val ∧ flags j=true ∧ poolLe domains pool i j ∧ poolLe domains pool j i := by
  constructor
  · intro h
    obtain ⟨row,hrow,htest⟩ := List.any_eq_true.mp h
    obtain ⟨j,hj,heq⟩ := List.mem_take_iff_getElem.mp hrow
    have hjN : j < N := by simpa only [pack,List.length_ofFn] using (lt_min_iff.mp hj).2
    let k : Fin N := ⟨j,hjN⟩
    have hroweq : (flags k,pool k)=row := by simpa [pack,k] using heq
    rw [←hroweq] at htest
    have ht : flags k=true ∧ ScopedWeakeningMachine.equivalent (pool k,(pool i,domains))=true := by
      simpa only [equivalentEnabled,Bool.and_eq_true] using htest
    exact ⟨k,(lt_min_iff.mp hj).1,ht.1,(equivalent_true_iff domains pool i k).mp ht.2⟩
  · rintro ⟨j,hji,hflag,hequiv⟩
    apply List.any_eq_true.mpr
    refine ⟨(flags j,pool j),?_,?_⟩
    · apply List.mem_take_iff_getElem.mpr
      refine ⟨j.val,?_,?_⟩
      · simp only [pack,List.length_ofFn]
        exact lt_min hji j.isLt
      · simp [pack]
    · simpa only [equivalentEnabled,Bool.and_eq_true] using
        (And.intro hflag ((equivalent_true_iff domains pool i j).mpr hequiv))

theorem entry_pack (domains : List (Finset D)) (pool : Fin N→Clause (D := D))
    (flags : Fin N→Bool) (i : Fin N) :
    (entry ((flags i,pool i),(i.val,(pack flags pool,domains)))).1=true ↔
      CoverageDeletion.First (active flags) (poolLe domains pool) i := by
  have hearlier : ((pack flags pool).take i.val).any
      (fun other=>equivalentEnabled (other,(pool i,domains)))=false ↔
      ∀j∈active flags,poolLe domains pool j i → poolLe domains pool i j → i.val≤j.val := by
    constructor
    · intro h j hj hji hij
      by_contra hn
      have ht := (earlier_eq_true_iff domains pool flags i).mpr
        ⟨j,by omega,(mem_active flags j).mp hj,hij,hji⟩
      rw [h] at ht
      cases ht
    · intro h
      apply Bool.eq_false_iff.mpr
      intro ht
      obtain ⟨j,hji,hflag,hij,hji'⟩ := (earlier_eq_true_iff domains pool flags i).mp ht
      have hle := h j ((mem_active flags j).mpr hflag) hji' hij
      omega
  simp only [entry,Bool.and_eq_true,Bool.not_eq_true',minimal_pack,hearlier,CoverageDeletion.First,
    CoverageDeletion.Minimal,mem_active,and_assoc]

def representativeFlags (domains : List (Finset D)) (pool : Fin N→Clause (D := D))
    (flags : Fin N→Bool) (i : Fin N) : Bool :=
  (entry ((flags i,pool i),(i.val,(pack flags pool,domains)))).1

theorem mask_pack (domains : List (Finset D)) (pool : Fin N→Clause (D := D)) (flags : Fin N→Bool) :
    mask (pack flags pool,domains)=pack (representativeFlags domains pool flags) pool := by
  have h := RationalRowMachine.mapFrom_ofFn entry (pack flags pool,domains) 0 N
    (fun i=>(flags i,pool i))
  simpa only [mask,pack,Nat.zero_add,representativeFlags,entry] using h

theorem active_representatives (domains : List (Finset D)) (pool : Fin N→Clause (D := D)) (flags : Fin N→Bool) :
    active (representativeFlags domains pool flags)=CoverageDeletion.firsts (active flags) (poolLe domains pool) := by
  ext i
  rw [mem_active,CoverageDeletion.mem_firsts]
  exact entry_pack domains pool flags i

theorem mem_rows_pack (domains : List (Finset D)) (pool : Fin N→Clause (D := D))
    (flags : Fin N→Bool) (c : Clause (D := D)) :
    c∈rows (pack flags pool,domains) ↔
      ∃i : Fin N,CoverageDeletion.First (active flags) (poolLe domains pool) i ∧ pool i=c := by
  rw [rows,mask_pack,mem_rows]
  simp only [pack,List.mem_ofFn,Prod.mk.injEq]
  constructor
  · rintro ⟨i,hflag,hc⟩
    exact ⟨i,(entry_pack domains pool flags i).mp hflag,hc⟩
  · rintro ⟨i,hi,hc⟩
    exact ⟨i,(entry_pack domains pool flags i).mpr hi,hc⟩

end ImpDichotomy.Complexity.CrucialRepresentativeMachine
