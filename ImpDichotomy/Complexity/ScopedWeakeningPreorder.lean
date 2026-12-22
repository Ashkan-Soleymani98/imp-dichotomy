import ImpDichotomy.Complexity.ScopedWeakeningCorrectness

/-! # The literal weakening preorder computed on current-domain scoped tables -/

namespace ImpDichotomy.Complexity.ScopedWeakeningMachine

open Algorithm

variable {D : Type} [Fintype D] [DecidableEq D] {n : ℕ}

def RowWeak (domains : CSP.Domains (Fin n) D)
    (small large : CSP.ScopedConstraint (Fin n) D) : Prop :=
  ∃hsub : small.scope⊆large.scope,∀row∈large.table,large.Admissible domains row →
    (fun i : small.scope => row ⟨i.val,hsub i.property⟩)∈small.table

theorem RowWeak.refl (domains : CSP.Domains (Fin n) D) (c : CSP.ScopedConstraint (Fin n) D) :
    RowWeak domains c c := ⟨Finset.Subset.refl _,fun _ h _ => h⟩

theorem RowWeak.trans (domains : CSP.Domains (Fin n) D) {a b c : CSP.ScopedConstraint (Fin n) D}
    (hab : RowWeak domains a b) (hbc : RowWeak domains b c) : RowWeak domains a c := by
  obtain ⟨hAB,hrowsAB⟩ := hab
  obtain ⟨hBC,hrowsBC⟩ := hbc
  refine ⟨hAB.trans hBC,?_⟩
  intro row hrow hadm
  have hB := hrowsBC row hrow hadm
  have hBA : b.Admissible domains (fun i : b.scope => row ⟨i.val,hBC i.property⟩) :=
    fun i => hadm ⟨i.val,hBC i.property⟩
  exact hrowsAB _ hB hBA

theorem tupleData_restrict_inter (S T : Finset (Fin n)) (hST : S⊆T) (a : T→D) :
    ScopedTableMachine.tupleData (T∩S) (fun i => a ⟨i.val,(Finset.mem_inter.mp i.property).1⟩)=
      ScopedTableMachine.tupleData S (fun i => a ⟨i.val,hST i.property⟩) := by
  have hscope : T∩S=S := Finset.inter_eq_right.mpr hST
  have h1 := ScopedTupleProjectionMachine.project_canonical T (T∩S) Finset.inter_subset_left a
  have h2 := ScopedTupleProjectionMachine.project_canonical T S hST a
  rw [congrArg ScopedTableMachine.scopeData hscope] at h1
  exact h1.symm.trans h2

theorem weaker_represents_iff (small large : CSP.ScopedConstraint (Fin n) D)
    (rawSmall rawLarge : ScopedTableMachine.ConstraintData (D := D))
    (hs : ScopedTableMachine.Represents small rawSmall) (hl : ScopedTableMachine.Represents large rawLarge)
    (domains : CSP.Domains (Fin n) D) :
    weaker (rawSmall,(rawLarge,List.ofFn domains))=true ↔ RowWeak domains small large := by
  rw [weaker_represents small large rawSmall rawLarge hs hl domains]
  constructor
  · rintro ⟨hsub,hrows⟩
    refine ⟨hsub,?_⟩
    intro a ha hadm
    let projected : (large.project domains small.scope).scope→D :=
      fun i => a ⟨i.val,(Finset.mem_inter.mp i.property).1⟩
    have hp : projected∈(large.project domains small.scope).table :=
      (large.mem_project_table domains small.scope projected).mpr ⟨a,ha,hadm,fun _ => rfl⟩
    obtain ⟨candidate,hcandidate,heq⟩ := hrows projected hp
    have htuple : ScopedTableMachine.tupleData small.scope candidate=
        ScopedTableMachine.tupleData small.scope (fun i => a ⟨i.val,hsub i.property⟩) :=
      heq.trans (tupleData_restrict_inter small.scope large.scope hsub a)
    exact tupleData_injective small.scope _ _ htuple ▸ hcandidate
  · rintro ⟨hsub,hrows⟩
    refine ⟨hsub,?_⟩
    intro row hrow
    obtain ⟨a,ha,hadm,heq⟩ := (large.mem_project_table domains small.scope row).mp hrow
    have hproj : (fun i : (large.project domains small.scope).scope =>
        a ⟨i.val,(Finset.mem_inter.mp i.property).1⟩)=row := funext heq
    refine ⟨fun i => a ⟨i.val,hsub i.property⟩,hrows a ha hadm,?_⟩
    rw [←hproj]
    exact (tupleData_restrict_inter small.scope large.scope hsub a).symm

end ImpDichotomy.Complexity.ScopedWeakeningMachine
