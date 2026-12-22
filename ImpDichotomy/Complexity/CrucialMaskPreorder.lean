import ImpDichotomy.Complexity.ScopedWeakeningPreorder
import ImpDichotomy.Complexity.CrucialIterationCorrectness
import ImpDichotomy.CSP.CrucialCoverageWitnesses

/-! # Exact finite-preorder semantics of the actual indexed mask operations -/

namespace ImpDichotomy.Complexity.CrucialMaskMachine

open CSP.Relations

variable {D : Type} [Fintype D] [DecidableEq D] {N : ℕ}

def pack (flags : Fin N→Bool) (pool : Fin N→Clause (D := D)) : State (D := D) :=
  List.ofFn (fun i=>(flags i,pool i))

def active (flags : Fin N→Bool) : Finset (Fin N) := Finset.univ.filter (fun i=>flags i=true)

/-- The order points from a stronger constraint to a weaker one. -/
def poolLe (domains : List (Finset D)) (pool : Fin N→Clause (D := D)) (i j : Fin N) : Prop :=
  ScopedWeakeningMachine.weaker (pool j,(pool i,domains))=true

instance poolLeDecidable (domains : List (Finset D)) (pool : Fin N→Clause (D := D)) :
    DecidableRel (poolLe domains pool) := fun _ _=>inferInstanceAs (Decidable (_=true))

theorem mem_active (flags : Fin N→Bool) (i : Fin N) : i∈active flags ↔ flags i=true := by
  simp only [active,Finset.mem_filter,Finset.mem_univ,true_and]

theorem minimal_pack (domains : List (Finset D)) (pool : Fin N→Clause (D := D))
    (flags : Fin N→Bool) (i : Fin N) :
    minimal (pack flags pool,(pool i,domains))=true ↔
      ∀j∈active flags,poolLe domains pool j i → poolLe domains pool i j := by
  have htest (j : Fin N) : minimalTest ((flags j,pool j),(pool i,domains))=true ↔
      flags j=true → poolLe domains pool j i → poolLe domains pool i j := by
    cases hf : flags j <;>
      cases hji : ScopedWeakeningMachine.weaker (pool i,(pool j,domains)) <;>
      cases hij : ScopedWeakeningMachine.weaker (pool j,(pool i,domains)) <;>
      simp [minimalTest,poolLe,hf,hji,hij]
  constructor
  · intro h j hj
    have hall := (List.all_eq_true.mp h) (flags j,pool j)
      (List.mem_ofFn.mpr ⟨j,rfl⟩)
    exact (htest j).mp hall ((mem_active flags j).mp hj)
  · intro h
    apply List.all_eq_true.mpr
    intro row hrow
    obtain ⟨j,rfl⟩ := List.mem_ofFn.mp hrow
    exact (htest j).mpr (fun hj=>h j ((mem_active flags j).mpr hj))

def removeFlags (domains : List (Finset D)) (pool : Fin N→Clause (D := D))
    (flags : Fin N→Bool) (i j : Fin N) : Bool :=
  flags j && !ScopedWeakeningMachine.equivalent (pool j,(pool i,domains))

theorem equivalent_true_iff (domains : List (Finset D)) (pool : Fin N→Clause (D := D)) (i j : Fin N) :
    ScopedWeakeningMachine.equivalent (pool j,(pool i,domains))=true ↔
      poolLe domains pool i j ∧ poolLe domains pool j i := by
  simp only [ScopedWeakeningMachine.equivalent,ScopedWeakeningMachine.swap,Bool.and_eq_true,poolLe]

theorem remove_pack (domains : List (Finset D)) (pool : Fin N→Clause (D := D))
    (hrefl : Reflexive (poolLe domains pool)) (flags : Fin N→Bool) (i : Fin N) :
    remove (pack flags pool,((i.val,pool i),domains))=pack (removeFlags domains pool flags i) pool := by
  have h := RationalRowMachine.mapFrom_ofFn removeEntry ((i.val,pool i),domains) 0 N
    (fun j=>(flags j,pool j))
  rw [show IndexedContextMapMachine.mapFrom removeEntry ((i.val,pool i),domains) 0
      (List.ofFn (fun j=>(flags j,pool j)))=remove (pack flags pool,((i.val,pool i),domains)) from rfl] at h
  rw [h]
  apply congrArg List.ofFn
  funext j
  by_cases hj : j=i
  · subst j
    have heq := (equivalent_true_iff domains pool i i).mpr ⟨hrefl i,hrefl i⟩
    simp only [removeEntry,removeFlags,Nat.zero_add,decide_true,Bool.true_or,heq,Bool.not_true,Bool.and_false]
  · have hval : j.val≠i.val := fun h=>hj (Fin.ext h)
    simp only [removeEntry,removeFlags,Nat.zero_add,hval,decide_false,Bool.false_or]

theorem active_removeFlags (domains : List (Finset D)) (pool : Fin N→Clause (D := D))
    (flags : Fin N→Bool) (i : Fin N) :
    active (removeFlags domains pool flags i)=CoverageDeletion.remove (active flags) (poolLe domains pool) i := by
  ext j
  rw [mem_active,CoverageDeletion.mem_remove,mem_active]
  have he := equivalent_true_iff domains pool i j
  cases hf : flags j <;> cases hc : ScopedWeakeningMachine.equivalent (pool j,(pool i,domains)) <;>
    simp_all only [removeFlags,Bool.false_and,Bool.false_eq_true,Bool.true_and,Bool.not_false,Bool.not_true,
      Bool.true_eq_false,and_false,false_and,not_false_eq_true,not_true_eq_false,true_and,and_true]
  all_goals tauto

theorem poolLe_reflexive {n : ℕ} (domains : CSP.Domains (Fin n) D)
    (pool : Fin N→Clause (D := D)) (typed : Fin N→CSP.ScopedConstraint (Fin n) D)
    (hreps : ∀i,ScopedTableMachine.Represents (typed i) (pool i)) :
    Reflexive (poolLe (List.ofFn domains) pool) := by
  intro i
  exact (ScopedWeakeningMachine.weaker_represents_iff _ _ _ _ (hreps i) (hreps i) domains).mpr
    (ScopedWeakeningMachine.RowWeak.refl domains _)

theorem poolLe_transitive {n : ℕ} (domains : CSP.Domains (Fin n) D)
    (pool : Fin N→Clause (D := D)) (typed : Fin N→CSP.ScopedConstraint (Fin n) D)
    (hreps : ∀i,ScopedTableMachine.Represents (typed i) (pool i)) :
    Transitive (poolLe (List.ofFn domains) pool) := by
  intro i j k hij hjk
  apply (ScopedWeakeningMachine.weaker_represents_iff _ _ _ _ (hreps k) (hreps i) domains).mpr
  exact ScopedWeakeningMachine.RowWeak.trans domains
    ((ScopedWeakeningMachine.weaker_represents_iff _ _ _ _ (hreps k) (hreps j) domains).mp hjk)
    ((ScopedWeakeningMachine.weaker_represents_iff _ _ _ _ (hreps j) (hreps i) domains).mp hij)

end ImpDichotomy.Complexity.CrucialMaskMachine
