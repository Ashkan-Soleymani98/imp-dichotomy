import ImpDichotomy.Algorithm.EvaluationListPruning
import ImpDichotomy.Algorithm.ProjectionOracle
import ImpDichotomy.Algebra.Subalgebras
import ImpDichotomy.Reconstruction.Absorption

/-! # Closing a finite evaluation basis under a multilinear operation

This is the algebraic core of paper Proposition A.1. Each round examines the
ordered operation tuples of the retained actual points and prunes the new
span. The subspace operator is extensive, so finite rational dimension bounds
the number of rounds independently of the size of the generated algebra.
-/

namespace ImpDichotomy.Algorithm.GeneratorClosure

open LinearAlgebra Reconstruction

variable {A : Type} {N k : ℕ}

theorem localTuples_mem_iff (xs : List A) (a : Fin k → A) : a ∈ localTuples xs k ↔ ∀ i, a i ∈ xs := by
  induction k with
  | zero => simp only [localTuples,List.mem_singleton]; exact ⟨fun _ i => Fin.elim0 i,fun _ => Subsingleton.elim _ _⟩
  | succ k ih =>
    constructor
    · intro h
      obtain ⟨x,hx,htmatch⟩ := List.mem_flatMap.mp h
      obtain ⟨t,htuple,rfl⟩ := List.mem_map.mp htmatch
      intro i
      refine Fin.cases hx (fun j => (ih t).mp htuple j) i
    · intro h
      exact List.mem_flatMap.mpr ⟨a 0,h 0,List.mem_map.mpr ⟨Fin.tail a,(ih (Fin.tail a)).mpr (fun i => h i.succ),Fin.cons_self_tail a⟩⟩

def images (op : (Fin k → A) → A) (selected : List A) : List A := (localTuples selected k).map op

def step (eval : A → Row N) (op : (Fin k → A) → A) (selected : List A) : List A :=
  evaluationPrune eval (selected++images op selected)

def run (eval : A → Row N) (op : (Fin k → A) → A) (generators : List A) : ℕ → List A
  | 0 => evaluationPrune eval generators
  | rounds+1 => step eval op (run eval op generators rounds)

noncomputable def multilinearHull (T : MultilinearMap ℚ (fun _ : Fin k => Row N) (Row N)) (H : Submodule ℚ (Row N)) :
    Submodule ℚ (Row N) := Submodule.span ℚ (Set.range (fun v : Fin k → H => T (fun i => (v i).val)))

noncomputable def spaceStep (T : MultilinearMap ℚ (fun _ : Fin k => Row N) (Row N)) (H : Submodule ℚ (Row N)) :
    Submodule ℚ (Row N) := H ⊔ multilinearHull T H

theorem le_spaceStep (T : MultilinearMap ℚ (fun _ : Fin k => Row N) (Row N)) (H : Submodule ℚ (Row N)) : H≤spaceStep T H := le_sup_left

theorem images_span (eval : A → Row N) (op : (Fin k → A) → A)
    (T : MultilinearMap ℚ (fun _ : Fin k => Row N) (Row N))
    (hcompat : ∀ a, T (fun i => eval (a i))=eval (op a)) (selected : List A) :
    selectedEvaluationSpan eval (images op selected)=multilinearHull T (selectedEvaluationSpan eval selected) := by
  classical
  apply le_antisymm
  · apply Submodule.span_le.mpr
    intro v hv
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hv
    obtain ⟨tuple,htuple,rfl⟩ := List.mem_map.mp ha
    have hm (i : Fin k) : eval (tuple i) ∈ selectedEvaluationSpan eval selected :=
      row_mem_rowSpan (List.mem_map.mpr ⟨tuple i,(localTuples_mem_iff selected tuple).mp htuple i,rfl⟩)
    rw [← hcompat]
    exact Submodule.subset_span ⟨fun i => ⟨eval (tuple i),hm i⟩,rfl⟩
  · apply Submodule.span_le.mpr
    rintro _ ⟨v,rfl⟩
    have hw : ∀ i : Fin k, ∃ w : Fin selected.length → ℚ,
        (∑ j, w j • eval (selected.get j))=(v i).val := by
      intro i
      exact (Submodule.mem_span_range_iff_exists_fun ℚ).mp
        ((selectedEvaluationSpan_eq_span_range eval selected) ▸ (v i).property)
    choose w hw using hw
    have heq : (fun i => (v i).val)=(fun i => ∑ j, w i j • eval (selected.get j)) := funext (fun i => (hw i).symm)
    change T (fun i => (v i).val) ∈ selectedEvaluationSpan eval (images op selected)
    rw [heq,MultilinearMap.map_sum]
    apply Submodule.sum_mem
    intro a _
    rw [MultilinearMap.map_smul_univ,hcompat]
    apply Submodule.smul_mem
    exact row_mem_rowSpan (List.mem_map.mpr ⟨op (fun i => selected.get (a i)),
      List.mem_map.mpr ⟨fun i => selected.get (a i),(localTuples_mem_iff selected _).mpr (fun i => List.get_mem _ _),rfl⟩,rfl⟩)

theorem step_span (eval : A → Row N) (op : (Fin k → A) → A)
    (T : MultilinearMap ℚ (fun _ : Fin k => Row N) (Row N))
    (hcompat : ∀ a, T (fun i => eval (a i))=eval (op a)) (selected : List A) :
    selectedEvaluationSpan eval (step eval op selected)=spaceStep T (selectedEvaluationSpan eval selected) := by
  rw [step,evaluationPrune_span]
  change rowSpan ((selected++images op selected).map eval)=_
  rw [List.map_append,rowSpan_append_eq_sup]
  exact congrArg (selectedEvaluationSpan eval selected ⊔ ·) (images_span eval op T hcompat selected)

theorem run_independent (eval : A → Row N) (op : (Fin k → A) → A) (G : List A) (rounds : ℕ) :
    EvaluationIndependent eval (run eval op G rounds) := by
  cases rounds <;> exact evaluationPrune_independent eval _

theorem run_length_le (eval : A → Row N) (op : (Fin k → A) → A) (G : List A) (rounds : ℕ) :
    (run eval op G rounds).length≤N := evaluationIndependent_length_le eval _ (run_independent eval op G rounds)

theorem run_generated (eval : A → Row N) (op : (Fin k → A) → A) (G : List A) (rounds : ℕ) :
    ∀ a ∈ run eval op G rounds, a ∈ Algebra.generated op {a | a ∈ G} := by
  induction rounds with
  | zero => exact evaluationPrune_sound eval _ G (fun _ h => Algebra.subset_generated op _ h)
  | succ rounds ih =>
    apply evaluationPrune_sound
    intro a ha
    rcases List.mem_append.mp ha with h | h
    · exact ih a h
    · obtain ⟨tuple,htuple,rfl⟩ := List.mem_map.mp h
      exact Algebra.isSubuniverse_generated op _ tuple (fun i => ih _ ((localTuples_mem_iff _ _).mp htuple i))

def iterateSpace (F : Submodule ℚ (Row N) → Submodule ℚ (Row N)) (H : Submodule ℚ (Row N)) : ℕ → Submodule ℚ (Row N)
  | 0 => H
  | n+1 => F (iterateSpace F H n)

theorem extensive_iteration_fixed (F : Submodule ℚ (Row N) → Submodule ℚ (Row N))
    (hF : ∀ H,H≤F H) (H : Submodule ℚ (Row N)) :
    F (iterateSpace F H (N+1))=iterateSpace F H (N+1) := by
  have hbound (j : ℕ) : Module.finrank ℚ (iterateSpace F H j)≤N := by
    simpa only [Row,Module.finrank_fin_fun] using Submodule.finrank_le (iterateSpace F H j)
  have hsome : ∃ j≤N, iterateSpace F H j=iterateSpace F H (j+1) := by
    by_contra h
    push_neg at h
    have hdim : ∀ j≤N+1,j≤Module.finrank ℚ (iterateSpace F H j) := by
      intro j
      induction j with
      | zero => intro _; omega
      | succ j ih =>
        intro hj
        have hi:=ih (by omega)
        have hlt : iterateSpace F H j < iterateSpace F H (j+1) :=
          lt_of_le_of_ne (hF _) (h j (by omega))
        have hr:=Submodule.finrank_lt_finrank_of_lt hlt
        omega
    have hd:=hdim (N+1) le_rfl
    have hb:=hbound (N+1)
    omega
  obtain ⟨j,hj,heq⟩:=hsome
  have hstable (m : ℕ) : iterateSpace F H (j+m)=iterateSpace F H j := by
    induction m with
    | zero => rfl
    | succ m ih => rw [Nat.add_succ,iterateSpace,ih]; exact heq.symm
  have hfinal : iterateSpace F H (N+1)=iterateSpace F H j := by
    have hnum : j+(N+1-j)=N+1 := by omega
    simpa only [hnum] using hstable (N+1-j)
  rw [hfinal]
  exact heq.symm

theorem run_span (eval : A → Row N) (op : (Fin k → A) → A)
    (T : MultilinearMap ℚ (fun _ : Fin k => Row N) (Row N))
    (hcompat : ∀ a, T (fun i => eval (a i))=eval (op a)) (G : List A) (rounds : ℕ) :
    selectedEvaluationSpan eval (run eval op G rounds)=iterateSpace (spaceStep T) (selectedEvaluationSpan eval G) rounds := by
  induction rounds with
  | zero => exact evaluationPrune_span eval G
  | succ rounds ih => rw [run,step_span eval op T hcompat,ih]; rfl

theorem closed_of_spaceStep_eq (T : MultilinearMap ℚ (fun _ : Fin k => Row N) (Row N))
    (H : Submodule ℚ (Row N)) (hfix : spaceStep T H=H) : ClosedUnder T H := by
  intro v hv
  have hin : T v ∈ multilinearHull T H := Submodule.subset_span ⟨fun i => ⟨v i,hv i⟩,rfl⟩
  have hs : T v ∈ spaceStep T H := (show multilinearHull T H ≤ spaceStep T H from le_sup_right) hin
  rwa [hfix] at hs

theorem run_initial_le (eval : A → Row N) (op : (Fin k → A) → A)
    (T : MultilinearMap ℚ (fun _ : Fin k => Row N) (Row N))
    (hcompat : ∀ a, T (fun i => eval (a i))=eval (op a)) (G : List A) (rounds : ℕ) :
    selectedEvaluationSpan eval G≤selectedEvaluationSpan eval (run eval op G rounds) := by
  induction rounds with
  | zero => exact (evaluationPrune_span eval G).ge
  | succ rounds ih => rw [run,step_span eval op T hcompat]; exact ih.trans (le_spaceStep T _)

theorem closure_basis (eval : A → Row N) (op : (Fin k → A) → A)
    (T : MultilinearMap ℚ (fun _ : Fin k => Row N) (Row N))
    (hcompat : ∀ a, T (fun i => eval (a i))=eval (op a)) (G : List A) :
    (∀ a ∈ run eval op G (N+1), a ∈ Algebra.generated op {a | a ∈ G}) ∧
    EvaluationIndependent eval (run eval op G (N+1)) ∧
    (run eval op G (N+1)).length≤N ∧
    selectedEvaluationSpan eval (run eval op G (N+1))=
      solutionEvaluationSpace eval (Algebra.generated op {a | a ∈ G}) := by
  refine ⟨run_generated eval op G (N+1),run_independent eval op G (N+1),run_length_le eval op G (N+1),?_⟩
  let H := selectedEvaluationSpan eval (run eval op G (N+1))
  have hfix : spaceStep T H=H := by
    rw [show H=iterateSpace (spaceStep T) (selectedEvaluationSpan eval G) (N+1) from run_span eval op T hcompat G (N+1)]
    exact extensive_iteration_fixed (spaceStep T) (le_spaceStep T) _
  have hclosed := closed_of_spaceStep_eq T H hfix
  have hpre : Algebra.IsSubuniverse op {a | eval a ∈ H} := by
    intro a ha
    change eval (op a) ∈ H
    rw [show eval (op a)=T (fun i => eval (a i)) from (hcompat a).symm]
    exact hclosed _ ha
  have hgen : Algebra.generated op {a | a ∈ G} ⊆ {a | eval a ∈ H} := by
    apply Algebra.generated_le hpre
    intro a ha
    exact run_initial_le eval op T hcompat G (N+1) (row_mem_rowSpan (List.mem_map.mpr ⟨a,ha,rfl⟩))
  apply le_antisymm
  · apply Submodule.span_le.mpr
    intro v hv
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hv
    exact Submodule.subset_span ⟨a,run_generated eval op G (N+1) a ha,rfl⟩
  · apply Submodule.span_le.mpr
    rintro _ ⟨a,ha,rfl⟩
    exact hgen ha

def examinedInputs (eval : A → Row N) (op : (Fin k → A) → A) (G : List A) : ℕ → ℕ
  | 0 => 0
  | rounds+1 => examinedInputs eval op G rounds+(images op (run eval op G rounds)).length

theorem examinedInputs_le (eval : A → Row N) (op : (Fin k → A) → A) (G : List A) (rounds : ℕ) :
    examinedInputs eval op G rounds≤rounds*N^k := by
  induction rounds with
  | zero => simp [examinedInputs]
  | succ rounds ih =>
    rw [examinedInputs,images,List.length_map,localTuples_length,Nat.succ_mul]
    exact Nat.add_le_add ih (Nat.pow_le_pow_left (run_length_le eval op G rounds) k)

end ImpDichotomy.Algorithm.GeneratorClosure
