import ImpDichotomy.CSP.IndependentPrefixSteps

/-! # Preservation of independence, determination and the exact learned image -/

namespace ImpDichotomy.CSP.HeterogeneousAffine.CoordinatePins

open Algebra Relations ScopedInstance Heterogeneous AffineLearning

variable {n r : ℕ} {Q : Fin n→Type} {v : ∀ x,(Fin r→Q x)→Q x}
    (W : ∀ x,LinearWitness (v x))
    (query : CoordinateQuery W) (alphabet : CoordinateAlphabets W)

theorem advanceIndependentPrefix_processed (last : CoordinateIndex W) (s : IndependentPrefixState W) :
    (advanceIndependentPrefix W query alphabet last s).processed=insert last s.processed := by
  classical
  by_cases hj : last∈s.processed
  · simp only [advanceIndependentPrefix,if_pos hj,Finset.insert_eq_of_mem hj]
  · rw [advanceIndependentPrefix,if_neg hj]
    split_ifs <;> rfl

theorem advanceIndependentPrefix_equations_length (last : CoordinateIndex W) (s : IndependentPrefixState W) :
    (advanceIndependentPrefix W query alphabet last s).equations.length≤s.equations.length+1 := by
  classical
  by_cases hj : last∈s.processed
  · simp only [advanceIndependentPrefix,if_pos hj]
    omega
  · rw [advanceIndependentPrefix,if_neg hj]
    split_ifs <;> simp only [List.length_cons] <;> omega

variable {D : Type} [Fintype D] [DecidableEq D] {m : ℕ} {w : (Fin r→D)→D}
    (B : ClosedDomains (X := Fin n) w)
    (P : System (Fin n) (fun x => (B.domains x : Set D)) m)
    (q : ∀ x,OperationHom (B.operation x) (v x))
    (hquery : ∀ T t,query T t=true ↔ HasCoordinateProjection W B P q T t)
    (complete : ∀ j z,z∈alphabet j)
    (hP : P.PreservedBy (fun x => B.operation x)) (hr : 2≤r)

include hquery complete hP hr in
omit [Fintype D] [DecidableEq D] in
theorem advanceIndependentPrefix_invariant (last : CoordinateIndex W) (s : IndependentPrefixState W)
    (hs : IndependentPrefixInvariant W B P q s) :
    IndependentPrefixInvariant W B P q (advanceIndependentPrefix W query alphabet last s) := by
  classical
  by_cases hj : last∈s.processed
  · simpa only [advanceIndependentPrefix,if_pos hj] using hs
  have hnew : last∉s.independent := fun h => hj (hs.subset h)
  have hzero := zeroFiberFull_iff W B P q query hquery alphabet complete hnew hP hr hs.independent
  by_cases hf : zeroFiberFull W query alphabet s.independent last=true
  · have hfull := hzero.mp hf
    rw [advanceIndependentPrefix,if_neg hj,if_pos hf]
    refine ⟨Finset.insert_subset_insert _ hs.subset,
      independent_insert_of_full W B P q last hfull,?_,?_⟩
    · intro a ha b hb hsame j hj
      rcases Finset.mem_insert.mp hj with he|hj
      · subst j
        exact hsame _ (Finset.mem_insert_self _ _)
      · exact hs.determines a ha b hb
          (fun j hj => hsame j (Finset.mem_insert_of_mem hj)) j hj
    · intro t
      change s.Holds W t ↔ HasCoordinateProjection W B P q (insert last s.processed) t
      rw [hs.exact t,projection_insert_iff W B P q hs.subset hs.determines last t,hfull]
      simp only [Set.mem_univ,and_true]
  · have hproper : solutionProjection B P W q s.independent last≠Set.univ :=
      fun h => hf (hzero.mpr h)
    have hdet := new_coordinate_determined_of_not_full W B P q last hP hr hs.independent hproper
    let e : LearnedProjectionEquation W :=
      ⟨s.independent,last,(learnFullProjection W s.independent last query (alphabet last)).1⟩
    have hrow (t) : e.Holds W t ↔
        ((fun j : s.independent => t j.val),t last)∈solutionProjection B P W q s.independent last :=
      learnFullProjection_correct B P W q s.independent last query hquery hnew hP hr hs.independent
        (alphabet last) (complete last) _ _
    rw [advanceIndependentPrefix,if_neg hj,if_neg hf]
    refine ⟨fun _ h => Finset.mem_insert_of_mem (hs.subset h),hs.independent,?_,?_⟩
    · intro a ha b hb hsame j hj
      rcases Finset.mem_insert.mp hj with he|hj
      · subst j
        exact hdet a ha b hb hsame _ (Finset.mem_singleton_self _)
      · exact hs.determines a ha b hb hsame j hj
    · intro t
      change (∀ row∈e::s.equations,row.Holds W t) ↔ _
      rw [List.forall_mem_cons]
      change (e.Holds W t ∧ s.Holds W t) ↔ _
      rw [hrow,hs.exact t,projection_insert_iff W B P q hs.subset hs.determines last t]
      exact and_comm

end ImpDichotomy.CSP.HeterogeneousAffine.CoordinatePins
