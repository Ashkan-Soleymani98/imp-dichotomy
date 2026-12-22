import ImpDichotomy.CSP.ParentedFreeSystemGluing

/-! # Literal parent-coded glued bodies and backgrounds are expanded covers -/

namespace ImpDichotomy.CSP.Heterogeneous.FreeSystemGluing.Parented

variable {X Z I J : Type} {A : X → Type} {p : Z → X} {boundary : I → Z}
    (C : J → Body A p boundary) {m : ℕ} (P : System X A m)

theorem code_body_constraint (j : J) (q : Fin (C j).count) :
    codeConstraint C (((C j).system.constraint q).mapVariables
      (copyName (A := fun z => A (p z)) boundary (fun j => (C j).bundle) j)
      (copyEquiv (A := fun z => A (p z)) boundary (fun j => (C j).bundle) j))=
      ((C j).system.constraint q).mapVariables
        (copyName (A := fun z => A (p z)) boundary (fun j => (C j).bundle) j)
        (copyParentEquiv C j) := rfl

theorem code_body_expandedAlternative
    (hC : ∀ j,ExpandedCovering P (C j).parent (C j).system)
    (j : J) (q : Fin (C j).count) :
    (codeConstraint C (((C j).system.constraint q).mapVariables
      (copyName (A := fun z => A (p z)) boundary (fun j => (C j).bundle) j)
      (copyEquiv (A := fun z => A (p z)) boundary (fun j => (C j).bundle) j))).ExpandedAlternative P (parent C) := by
  rw [code_body_constraint]
  exact ((C j).system.constraint q).mapVariables_expandedAlternative _ _
    (parent_copyName C j) (copyParentEquiv_readback C j) P ((hC j).constraint q)

set_option maxHeartbeats 1000000 in
theorem code_background_expandedAlternative {l : ℕ}
    (Q : System Z (fun z => A (p z)) l) (hQ : ExpandedCovering P p Q) (q : Fin l) :
    (codeConstraint C ((Q.constraint q).mapVariables Sum.inl (fun _ => Equiv.refl _))).ExpandedAlternative
      P (parent C) := by
  change ((Q.constraint q).mapVariables Sum.inl (fun _ => Equiv.refl _)).ExpandedAlternative P (parent C)
  exact (Q.constraint q).mapVariables_expandedAlternative (p := p) (q := parent C)
    Sum.inl (fun z => Equiv.refl (A (p z)))
    (fun _ => rfl) (fun _ _ => rfl) P (hQ.constraint q)

noncomputable def body (j : J) := codeSystem C
  (selectedBody (A := fun z => A (p z)) boundary (fun j => (C j).bundle) j)

noncomputable def background [Fintype J] (j : J) {l : ℕ} (Q : System Z (fun z => A (p z)) l) :=
  codeSystem C (selectedBackground (A := fun z => A (p z)) boundary (fun j => (C j).bundle) j Q)

theorem body_expanded (hC : ∀ j,ExpandedCovering P (C j).parent (C j).system) (j : J) :
    ExpandedCovering P (parent C) (body C j) := by
  constructor
  intro q
  have hc := List.get_mem
    (bodyConstraints (A := fun z => A (p z)) boundary (fun j => (C j).bundle) j) q
  obtain ⟨r,hr⟩ := List.mem_ofFn.mp hc
  change (codeConstraint C
    ((bodyConstraints (A := fun z => A (p z)) boundary (fun j => (C j).bundle) j).get q)).ExpandedAlternative P (parent C)
  rw [←hr]
  exact code_body_expandedAlternative C P hC j r

theorem background_expanded [Fintype J]
    (hC : ∀ j,ExpandedCovering P (C j).parent (C j).system)
    (j : J) {l : ℕ} (Q : System Z (fun z => A (p z)) l) (hQ : ExpandedCovering P p Q) :
    ExpandedCovering P (parent C) (background C j Q) := by
  classical
  constructor
  intro q
  let clauses := otherConstraints (A := fun z => A (p z)) boundary (fun j => (C j).bundle) j++
    backgroundConstraints (A := fun z => A (p z)) boundary (fun j => (C j).bundle) Q
  have hc := List.get_mem clauses q
  change (codeConstraint C (clauses.get q)).ExpandedAlternative P (parent C)
  generalize heq : clauses.get q=c at hc ⊢
  rcases List.mem_append.mp hc with hc | hc
  · change c∈(Finset.univ : Finset J).toList.flatMap
      (fun t => if t=j then [] else bodyConstraints (A := fun z => A (p z)) boundary (fun j => (C j).bundle) t) at hc
    obtain ⟨t,_,hc⟩ := List.mem_flatMap.mp hc
    by_cases ht : t=j
    · simp only [if_pos ht,List.not_mem_nil] at hc
    · rw [if_neg ht] at hc
      obtain ⟨r,hr⟩ := List.mem_ofFn.mp hc
      rw [←hr]
      exact code_body_expandedAlternative C P hC t r
  · obtain ⟨r,hr⟩ := List.mem_ofFn.mp hc
    rw [←hr]
    exact code_background_expandedAlternative C P Q hQ r

theorem whole_expanded [Fintype J]
    (hC : ∀ j,ExpandedCovering P (C j).parent (C j).system)
    (j : J) {l : ℕ} (Q : System Z (fun z => A (p z)) l) (hQ : ExpandedCovering P p Q) :
    ExpandedCovering P (parent C) (NativeParallelogram.whole (body C j) (background C j Q)) := by
  constructor
  intro q
  refine Fin.addCases (fun t => ?_) (fun t => ?_) q
  · change ((NativeParallelogram.whole (body C j) (background C j Q)).constraint _).ExpandedAlternative P (parent C)
    rw [show (NativeParallelogram.whole (body C j) (background C j Q)).constraint (t.castAdd _)=
      (body C j).constraint t from Fin.addCases_left (motive := fun _ => Constraint (Variables C) (fun z => A (parent C z))) (left := (body C j).constraint) (right := (background C j Q).constraint) t]
    exact (body_expanded C P hC j).constraint t
  · change ((NativeParallelogram.whole (body C j) (background C j Q)).constraint _).ExpandedAlternative P (parent C)
    rw [show (NativeParallelogram.whole (body C j) (background C j Q)).constraint (t.natAdd _)=
      (background C j Q).constraint t from Fin.addCases_right (motive := fun _ => Constraint (Variables C) (fun z => A (parent C z))) (left := (body C j).constraint) (right := (background C j Q).constraint) t]
    exact (background_expanded C P hC j Q hQ).constraint t

theorem parent_surjective (hp : Function.Surjective p) : Function.Surjective (parent C) := by
  intro x
  obtain ⟨z,hz⟩ := hp x
  exact ⟨.inl z,hz⟩

end ImpDichotomy.CSP.Heterogeneous.FreeSystemGluing.Parented
