import ImpDichotomy.CSP.NativePathImages

/-! # A cycle-consistent copied path with a nonfull dangling image

Boolean parity on three variables together with equality of the first two
is cycle consistent, but every global solution has third coordinate false.
The same obstruction occurs in its literal native copied closed path.
Thus the repeated-variable image condition used by the PC path proof cannot
be replaced by an assertion of subdirectness at all copied arguments.
-/

namespace ImpDichotomy.CSP.NativePathProjectionExample

open Algebra ScopedInstance ConstraintPath

def xorOperation (a : Fin 3 → Bool) : Bool :=
  Bool.xor (Bool.xor (a 0) (a 1)) (a 2)

def language : ImpDichotomy.Language Bool where
  relationCount := 2
  arity := Fin.cases 3 (fun _ => 2)
  table := Fin.cases (Finset.univ.filter (fun a : Fin 3 → Bool => xorOperation a = false))
    (fun _ => Finset.univ.filter (fun a : Fin 2 → Bool => a 0 = a 1))

def parityConstraint : ImpDichotomy.Constraint language (Fin 3) :=
  ⟨⟨0, by decide⟩, id⟩

def equalityConstraint : ImpDichotomy.Constraint language (Fin 3) :=
  ⟨⟨1, by decide⟩, fun i => ⟨i.val, by have hi : i.val<2 := i.isLt; omega⟩⟩

def problem : Instance language (Fin 3) :=
  ⟨[parityConstraint, equalityConstraint]⟩

def domains : ClosedDomains (X := Fin 3) xorOperation where
  domains := fun _ => Finset.univ
  closed := by intro x a ha; exact Finset.mem_univ _

theorem operation_preserves : Preserves language xorOperation := by
  unfold Preserves
  decide +kernel

theorem operation_special_wnu : IsSpecialWeakNearUnanimity xorOperation := by
  unfold IsSpecialWeakNearUnanimity IsWeakNearUnanimity
  decide +kernel

theorem local_diagonal (c : ImpDichotomy.Constraint language (Fin 3))
    (hc : c ∈ problem.constraints) (i j : Fin (language.arity c.symbol)) (a : Bool) :
    ∃ u ∈ language.table c.symbol, TupleAdmissible c domains.domains u ∧ u i=a ∧ u j=a := by
  have hparity : ∀ (i j : Fin 3) (a : Bool),
      ∃ u ∈ language.table parityConstraint.symbol,
        TupleAdmissible parityConstraint domains.domains u ∧ u i=a ∧ u j=a := by
    decide +kernel
  have hequality : ∀ (i j : Fin 2) (a : Bool),
      ∃ u ∈ language.table equalityConstraint.symbol,
        TupleAdmissible equalityConstraint domains.domains u ∧ u i=a ∧ u j=a := by
    decide +kernel
  simp only [problem, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl
  · exact hparity i j a
  · exact hequality i j a

theorem path_diagonal {x y : Fin 3} (path : ConstraintPath problem x y) (a : Bool) :
    path.Supports domains.domains a a := by
  induction path with
  | nil x => exact ⟨rfl, Finset.mem_univ _⟩
  | cons link rest ih =>
    exact ⟨a, local_diagonal link.constraint link.member link.first link.last a, ih⟩

theorem cycle_consistent : IsCycleConsistent problem domains.domains := by
  constructor
  · intro c hc i a ha
    obtain ⟨u, hu, hadm, hi, _⟩ := local_diagonal c hc i i a
    exact ⟨u, hu, hadm, hi⟩
  · intro x a ha path
    exact path_diagonal path a

theorem solution_third_false {a : Fin 3 → Bool} (ha : a ∈ problem.Solutions) : a 2=false := by
  have hp := ha parityConstraint (by simp [problem])
  have he := ha equalityConstraint (by simp [problem])
  have hp' : xorOperation a=false := (Finset.mem_filter.mp hp).2
  have he' : a 0=a 1 := (Finset.mem_filter.mp he).2
  simpa [xorOperation, he'] using hp'

theorem has_solution : problem.Solutions.Nonempty := by
  refine ⟨fun _ => false, ?_⟩
  intro c hc
  simp only [problem, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl
  · unfold Constraint.Satisfied
    decide +kernel
  · unfold Constraint.Satisfied
    decide +kernel

def parityLink : ConstraintLink problem (0 : Fin 3) 1 :=
  ⟨parityConstraint, by simp [problem], ⟨0, by decide⟩, ⟨1, by decide⟩, rfl, rfl⟩

def equalityLink : ConstraintLink problem (1 : Fin 3) 0 :=
  ⟨equalityConstraint, by simp [problem], ⟨1, by decide⟩, ⟨0, by decide⟩, rfl, rfl⟩

def path : ConstraintPath problem (0 : Fin 3) 0 :=
  .cons parityLink (.cons equalityLink (.nil 0))

noncomputable abbrev presentation := Native.presentation domains operation_preserves path

def dangling : presentation.Index := .inl (2 : Fin 3)

theorem dangling_not_junction : dangling ∉ path.junctions domains operation_preserves := by
  change ¬ ((2 : Fin 3)=0 ∨ (2 : Fin 3)=1)
  decide +kernel

theorem closed_row_third_false (row : presentation.Index → Bool)
    (hrow : row ∈ presentation.loopRows) : row dangling=false := by
  rcases hrow with ⟨hrow, hclose⟩
  have hparity : xorOperation (fun i => row (.inl i))=false := (Finset.mem_filter.mp hrow.1).2
  have heq : row (.inr (.inl (0 : Fin 2))) = row (.inr (.inl (1 : Fin 2))) :=
    (Finset.mem_filter.mp hrow.2.2.1.1).2
  have hfirst : row (.inl (0 : Fin 3))=row (.inr (.inr ())) := hclose
  have hlast : row (.inr (.inl (0 : Fin 2)))=row (.inr (.inr ())) := hrow.2.2.1.2.2.2
  have hglue : row (.inl (1 : Fin 3))=row (.inr (.inl (1 : Fin 2))) := hrow.2.2.2
  have he : row (.inl (0 : Fin 3))=row (.inl (1 : Fin 3)) :=
    hfirst.trans (hlast.symm.trans (heq.trans hglue.symm))
  simpa [xorOperation, he, dangling] using hparity

theorem closed_solution_third_false
    (a : ∀ i, Native.Carrier domains operation_preserves path i)
    (ha : a ∈ (Native.closedSystem domains operation_preserves path).Solutions) :
    (a dangling).val=false :=
  closed_row_third_false _ ((Native.closed_solutions_iff domains operation_preserves path a).mp ha)

theorem closed_dangling_image_not_full :
    ¬ ∀ b : Native.Carrier domains operation_preserves path dangling,
      ∃ a∈(Native.closedSystem domains operation_preserves path).Solutions, a dangling=b := by
  intro h
  obtain ⟨a, ha, he⟩ := h ⟨true, Finset.mem_univ _⟩
  have hf := closed_solution_third_false a ha
  rw [he] at hf
  exact Bool.noConfusion hf

end ImpDichotomy.CSP.NativePathProjectionExample
