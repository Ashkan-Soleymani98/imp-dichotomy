import ImpDichotomy.Complexity.AffineEquationTransport
import ImpDichotomy.Complexity.FiniteFieldBasisCorrectness

/-! # Strict kernel-rank descent for a satisfiable proper learned cut

The homogeneous kernel after appending a row is the old kernel intersected
with that row's zero space. A nonzero learned parameter coefficient excludes
one actual old kernel direction. Inconsistent appended systems are kept as
a separate rejecting Gaussian branch.
-/

namespace ImpDichotomy.Complexity.AffineEquationTransport

open FiniteFieldBasisMachine FiniteFieldPinMachine CSP.FiniteFieldColumnElimination
open scoped BigOperators

variable {F : Type} [Field F] [Fintype F] [DecidableEq F] {n k : ℕ}

theorem mem_kernel_append (rows : List (Equation F n)) (r : Equation F n) (v : Fin n → F) :
    v∈kernel (rows++[r]) ↔ v∈kernel rows ∧ dot r.2 v=0 := by
  rw [mem_kernel,mem_kernel]
  constructor
  · intro h
    exact ⟨fun s hs => h s (List.mem_append_left _ hs),h r (List.mem_append_right _ List.mem_cons_self)⟩
  · rintro ⟨hold,hnew⟩ s hs
    rcases List.mem_append.mp hs with hs|hs
    · exact hold s hs
    · have he : s=r:=List.mem_singleton.mp hs
      subst s
      exact hnew

theorem kernel_append_le (rows : List (Equation F n)) (r : Equation F n) : kernel (rows++[r])≤kernel rows :=
  fun v hv => ((mem_kernel_append rows r v).mp hv).1

theorem kernel_append_lt_of_direction (rows : List (Equation F n)) (r : Equation F n)
    (v : Fin n → F) (hv : v∈kernel rows) (hne : dot r.2 v≠0) : kernel (rows++[r])<kernel rows := by
  apply lt_of_le_of_ne (kernel_append_le rows r)
  intro he
  have hv' : v∈kernel (rows++[r]):=he.symm ▸ hv
  exact hne ((mem_kernel_append rows r v).mp hv').2

theorem parameterize_solution_iff (rows : List (Equation F n)) (point : Fin n → F)
    (hpoint : point∈solutionSet rows) (basis : Fin k → Fin n → F)
    (hspan : Submodule.span F (Set.range basis)=kernel rows) (y : Fin n → F) :
    y∈solutionSet rows ↔ ∃ z : Fin k → F,parameterize point basis z=y := by
  rw [solution_iff_sub_kernel rows point hpoint,hspan.symm,Submodule.mem_span_range_iff_exists_fun]
  constructor
  · rintro ⟨z,hz⟩
    refine ⟨z,?_⟩
    rw [parameterize,hz]
    abel
  · rintro ⟨z,hz⟩
    refine ⟨z,?_⟩
    rw [←hz,parameterize]
    abel

theorem append_transported_satisfiable_iff (rows : List (Equation F n)) (point a : Fin n → F)
    (hpoint : point∈solutionSet rows) (basis : Fin k → Fin n → F)
    (hspan : Submodule.span F (Set.range basis)=kernel rows)
    (anchor c : Fin k → F) (target : F) (ha : ∀ i,dot a (basis i)=c i) :
    Satisfiable (rows++[transportedRow point a anchor c target]) ↔
      ∃ z : Fin k → F,(CSP.AffineLearning.AnchoredEquation.mk anchor c target).Holds z := by
  constructor
  · rintro ⟨y,hy⟩
    have hyold : y∈solutionSet rows:=fun r hr => hy r (List.mem_append_left _ hr)
    obtain ⟨z,hz⟩:=(parameterize_solution_iff rows point hpoint basis hspan y).mp hyold
    refine ⟨z,?_⟩
    apply (transportedRow_correct point a basis anchor c target ha z).mp
    rw [hz]
    exact hy _ (List.mem_append_right _ List.mem_cons_self)
  · rintro ⟨z,hz⟩
    refine ⟨parameterize point basis z,?_⟩
    intro r hr
    rcases List.mem_append.mp hr with hr|hr
    · exact ((parameterize_solution_iff rows point hpoint basis hspan _).mpr ⟨z,rfl⟩) r hr
    · have he : r=transportedRow point a anchor c target:=List.mem_singleton.mp hr
      subst r
      exact (transportedRow_correct point a basis anchor c target ha z).mpr hz

theorem coefficients_nonzero_of_proper_satisfiable (anchor c : Fin k → F) (target : F)
    (hsat : ∃ z : Fin k → F,(CSP.AffineLearning.AnchoredEquation.mk anchor c target).Holds z)
    (hproper : ∃ z : Fin k → F,¬(CSP.AffineLearning.AnchoredEquation.mk anchor c target).Holds z) :
    ∃ i,c i≠0 := by
  classical
  by_contra h
  push_neg at h
  obtain ⟨z,hz⟩:=hsat
  have ht : target=0 := by
    change (∑ i,c i*(z i-anchor i))=target at hz
    simpa only [h,zero_mul,Finset.sum_const_zero] using hz.symm
  obtain ⟨y,hy⟩:=hproper
  apply hy
  simp only [CSP.AffineLearning.AnchoredEquation.Holds,h,zero_mul,Finset.sum_const_zero,ht]

theorem rank_drop_of_proper_satisfiable (rows : List (Equation F n)) (point a : Fin n → F)
    (basis : Fin k → Fin n → F) (hspan : Submodule.span F (Set.range basis)=kernel rows)
    (anchor c : Fin k → F) (target : F) (ha : ∀ i,dot a (basis i)=c i)
    (hsat : ∃ z : Fin k → F,(CSP.AffineLearning.AnchoredEquation.mk anchor c target).Holds z)
    (hproper : ∃ z : Fin k → F,¬(CSP.AffineLearning.AnchoredEquation.mk anchor c target).Holds z) :
    Module.finrank F (kernel (rows++[transportedRow point a anchor c target]))<Module.finrank F (kernel rows) := by
  obtain ⟨i,hci⟩:=coefficients_nonzero_of_proper_satisfiable anchor c target hsat hproper
  apply Submodule.finrank_lt_finrank_of_lt
  apply kernel_append_lt_of_direction rows _ (basis i)
  · rw [←hspan]
    exact Submodule.subset_span ⟨i,rfl⟩
  · exact (ha i) ▸ hci

theorem rank_drop_of_satisfiable_one (rows : List (Equation F n)) (point a : Fin n → F)
    (hpoint : point∈solutionSet rows) (basis : Fin k → Fin n → F)
    (hspan : Submodule.span F (Set.range basis)=kernel rows)
    (anchor c : Fin k → F) (ha : ∀ i,dot a (basis i)=c i)
    (hsat : Satisfiable (rows++[transportedRow point a anchor c 1])) :
    Module.finrank F (kernel (rows++[transportedRow point a anchor c 1]))<Module.finrank F (kernel rows) := by
  apply rank_drop_of_proper_satisfiable rows point a basis hspan anchor c 1 ha
  · exact (append_transported_satisfiable_iff rows point a hpoint basis hspan anchor c 1 ha).mp hsat
  · refine ⟨anchor,?_⟩
    simp [CSP.AffineLearning.AnchoredEquation.Holds]

end ImpDichotomy.Complexity.AffineEquationTransport
