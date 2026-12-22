import ImpDichotomy.CSP.NonlinkedComponentBounds
import ImpDichotomy.CSP.NativeIncidencePaths

/-!
# Finite linked-component search using only strictly smaller recursive calls

Each queried instance is the literal pruned linked-component restriction.
Correctness of the recursive solver is required only at strictly smaller
maximum domain size. The finite seed list has at most one entry for each
value in the chosen root domain. Component data remain noncomputable here;
this theorem makes no claim about a graph-construction machine runtime.
-/

namespace ImpDichotomy.CSP.Heterogeneous

open Algebra Relations ScopedInstance

variable {D : Type} [Fintype D] [DecidableEq D] {n m : ℕ}
    {B : Fin n→Finset D}

noncomputable def System.nonlinkedComponentInputs
    (P : System (Fin n) (fun x => (B x : Set D)) m) (x : Fin n) : List (ScopedInstance (Fin n) D) :=
  (B x).attach.toList.map (fun c => P.nonlinkedComponentInput x c)

noncomputable def System.solveNonlinkedFromRoot
    (P : System (Fin n) (fun x => (B x : Set D)) m) (x : Fin n)
    (solve : ScopedInstance (Fin n) D→Bool) : Bool :=
  (P.nonlinkedComponentInputs x).any solve

theorem System.nonlinkedComponentInputs_length
    (P : System (Fin n) (fun x => (B x : Set D)) m) (x : Fin n) :
    (P.nonlinkedComponentInputs x).length=(B x).card := by
  rw [System.nonlinkedComponentInputs,List.length_map,Finset.length_toList]
  exact Finset.card_attach

theorem System.nonlinkedComponentInputs_length_le
    (P : System (Fin n) (fun x => (B x : Set D)) m) (x : Fin n) :
    (P.nonlinkedComponentInputs x).length≤Fintype.card D := by
  rw [P.nonlinkedComponentInputs_length]
  exact Finset.card_le_univ _

theorem System.nonlinkedComponentInputs_maxDomainSize_lt
    (P : System (Fin n) (fun x => (B x : Set D)) m) (hcycle : P.IsPathCycleConsistent)
    (hpaths : ∀ {y z},P.Occurs y → P.Occurs z → Nonempty (ConstraintPath P y z))
    {x : Fin n} (hx : P.Occurs x) {a b : (B x : Set D)}
    (hab : (a,b)∉P.LinkedPairs x x) :
    ∀ Q∈P.nonlinkedComponentInputs x,Q.maxDomainSize<P.toScoped.maxDomainSize := by
  intro Q hQ
  obtain ⟨c,_,rfl⟩ := List.mem_map.mp hQ
  exact P.nonlinkedComponentInput_maxDomainSize_lt hcycle hpaths hx hab c

theorem System.solveNonlinkedFromRoot_correct_of_smaller
    (P : System (Fin n) (fun x => (B x : Set D)) m) (hcycle : P.IsPathCycleConsistent)
    (hne : ∀ y,(B y).Nonempty)
    (hpaths : ∀ {y z},P.Occurs y → P.Occurs z → Nonempty (ConstraintPath P y z))
    {x : Fin n} (hx : P.Occurs x) {a b : (B x : Set D)}
    (hab : (a,b)∉P.LinkedPairs x x)
    (solve : ScopedInstance (Fin n) D→Bool)
    (hIH : ∀ Q : ScopedInstance (Fin n) D,Q.maxDomainSize<P.toScoped.maxDomainSize →
      (solve Q=true ↔ Q.Solutions.Nonempty)) :
    P.solveNonlinkedFromRoot x solve=true ↔ P.Solutions.Nonempty := by
  classical
  simp only [System.solveNonlinkedFromRoot,System.nonlinkedComponentInputs,List.any_map,
    List.any_eq_true,Finset.mem_toList]
  rw [P.satisfiable_iff_exists_nonlinkedComponentInput hcycle hne hpaths hx]
  constructor
  · rintro ⟨c,_,hc⟩
    exact ⟨c,(hIH _ (P.nonlinkedComponentInput_maxDomainSize_lt hcycle hpaths hx hab c)).mp hc⟩
  · rintro ⟨c,hc⟩
    exact ⟨c,Finset.mem_attach _ c,(hIH _ (P.nonlinkedComponentInput_maxDomainSize_lt hcycle hpaths hx hab c)).mpr hc⟩

omit [Fintype D] [DecidableEq D] in
theorem System.exists_nonlinked_root (P : System (Fin n) (fun x => (B x : Set D)) m)
    (hnl : ¬P.IsLinked) :
    ∃ x,P.Occurs x ∧ ∃ a b : (B x : Set D),(a,b)∉P.LinkedPairs x x := by
  classical
  unfold System.IsLinked at hnl
  push_neg at hnl
  obtain ⟨x,hx,a,b,hab⟩ := hnl
  exact ⟨x,hx,a,b,hab⟩

theorem System.exists_correct_nonlinked_root_search
    (P : System (Fin n) (fun x => (B x : Set D)) m) (hcycle : P.IsPathCycleConsistent)
    (hne : ∀ y,(B y).Nonempty) (hnf : ¬P.toScoped.IsFragmented) (hnl : ¬P.IsLinked)
    (solve : ScopedInstance (Fin n) D→Bool)
    (hIH : ∀ Q : ScopedInstance (Fin n) D,Q.maxDomainSize<P.toScoped.maxDomainSize →
      (solve Q=true ↔ Q.Solutions.Nonempty)) :
    ∃ x,P.Occurs x ∧
      (P.solveNonlinkedFromRoot x solve=true ↔ P.Solutions.Nonempty) ∧
      (∀ Q∈P.nonlinkedComponentInputs x,Q.maxDomainSize<P.toScoped.maxDomainSize) ∧
      (P.nonlinkedComponentInputs x).length≤Fintype.card D := by
  obtain ⟨x,hx,a,b,hab⟩ := P.exists_nonlinked_root hnl
  have hpaths : ∀ {y z},P.Occurs y → P.Occurs z → Nonempty (ConstraintPath P y z) :=
    fun hy hz => P.native_path_of_toScoped_not_fragmented hnf hy hz
  exact ⟨x,hx,P.solveNonlinkedFromRoot_correct_of_smaller hcycle hne hpaths hx hab solve hIH,
    P.nonlinkedComponentInputs_maxDomainSize_lt hcycle hpaths hx hab,P.nonlinkedComponentInputs_length_le x⟩

end ImpDichotomy.CSP.Heterogeneous
