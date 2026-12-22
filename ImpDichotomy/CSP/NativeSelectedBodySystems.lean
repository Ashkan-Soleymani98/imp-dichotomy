import ImpDichotomy.CSP.NativeFreeSystemGluing
import ImpDichotomy.CSP.NativeParallelogramReplacement

/-! # Literal selected body and all remaining native conjuncts -/

namespace ImpDichotomy.CSP.Heterogeneous.FreeSystemGluing

variable {I Z J : Type} {A : Z → Type}
    (boundary : I → Z) (C : J → Body I (fun i => A (boundary i)))

noncomputable instance variablesFintype [Fintype Z] [Fintype J] :
    Fintype (Variables boundary C) := Fintype.ofFinite _

noncomputable def selectedBody (r : J) := ConstraintList.system (bodyConstraints boundary C r)

noncomputable def otherConstraints [Fintype J] (r : J) :
    List (Constraint (Variables boundary C) (Carrier boundary C)) := by
  classical
  exact (Finset.univ : Finset J).toList.flatMap (fun j => if j=r then [] else bodyConstraints boundary C j)

noncomputable def selectedBackground [Fintype J] (r : J) {l : ℕ} (Q : System Z A l) :=
  ConstraintList.system (otherConstraints boundary C r++backgroundConstraints boundary C Q)

noncomputable def selectedWhole [Fintype J] (r : J) {l : ℕ} (Q : System Z A l) :=
  NativeParallelogram.whole (selectedBody boundary C r) (selectedBackground boundary C r Q)

theorem otherConstraints_satisfied_iff [Fintype J] (r : J) (t : ∀ z,Carrier boundary C z) :
    (∀ c∈otherConstraints boundary C r,c.Satisfies t) ↔
      ∀ j,j≠r → readBody boundary C j t∈(C j).system.Solutions := by
  classical
  constructor
  · intro h j hj
    apply (bodyConstraints_satisfied_iff boundary C j t).mp
    intro c hc
    apply h c
    change c∈(Finset.univ : Finset J).toList.flatMap (fun q => if q=r then [] else bodyConstraints boundary C q)
    apply List.mem_flatMap.mpr
    exact ⟨j,Finset.mem_toList.mpr (Finset.mem_univ _),by simpa only [if_neg hj] using hc⟩
  · intro h c hc
    change c∈(Finset.univ : Finset J).toList.flatMap (fun q => if q=r then [] else bodyConstraints boundary C q) at hc
    obtain ⟨j,_,hc⟩ := List.mem_flatMap.mp hc
    by_cases hj : j=r
    · simpa only [if_pos hj,List.not_mem_nil] using hc
    · apply (bodyConstraints_satisfied_iff boundary C j t).mpr (h j hj) c
      simpa only [if_neg hj] using hc

theorem selectedBody_solutions_iff (r : J) (t : ∀ z,Carrier boundary C z) :
    t∈(selectedBody boundary C r).Solutions ↔ readBody boundary C r t∈(C r).system.Solutions := by
  rw [selectedBody,ConstraintList.solutions_iff]
  exact bodyConstraints_satisfied_iff boundary C r t

theorem selectedBackground_solutions_iff [Fintype J] (r : J) {l : ℕ} (Q : System Z A l)
    (t : ∀ z,Carrier boundary C z) :
    t∈(selectedBackground boundary C r Q).Solutions ↔
      (∀ j,j≠r → readBody boundary C j t∈(C j).system.Solutions) ∧
        readBackground boundary C t∈Q.Solutions := by
  rw [selectedBackground,ConstraintList.solutions_iff]
  constructor
  · intro h
    exact ⟨(otherConstraints_satisfied_iff boundary C r t).mp
      (fun c hc => h c (List.mem_append_left _ hc)),
      (backgroundConstraints_satisfied_iff boundary C Q t).mp
        (fun c hc => h c (List.mem_append_right _ hc))⟩
  · rintro ⟨hother,hQ⟩ c hc
    rcases List.mem_append.mp hc with hc | hc
    · exact (otherConstraints_satisfied_iff boundary C r t).mpr hother c hc
    · exact (backgroundConstraints_satisfied_iff boundary C Q t).mpr hQ c hc

theorem selectedWhole_solutions_iff [Fintype J] (r : J) {l : ℕ} (Q : System Z A l)
    (t : ∀ z,Carrier boundary C z) :
    t∈(selectedWhole boundary C r Q).Solutions ↔
      (∀ j,readBody boundary C j t∈(C j).system.Solutions) ∧ readBackground boundary C t∈Q.Solutions := by
  classical
  rw [selectedWhole,NativeParallelogram.whole_solutions_iff,selectedBody_solutions_iff,
    selectedBackground_solutions_iff]
  constructor
  · rintro ⟨hr,hother,hQ⟩
    refine ⟨fun j => ?_,hQ⟩
    by_cases hj : j=r
    · subst j
      exact hr
    · exact hother j hj
  · rintro ⟨hall,hQ⟩
    exact ⟨hall r,(fun j _ => hall j),hQ⟩

end ImpDichotomy.CSP.Heterogeneous.FreeSystemGluing
