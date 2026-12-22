import ImpDichotomy.CSP.ParentedGluedAlgebras

/-! # Glued covers with an additional actual original-parent map -/

namespace ImpDichotomy.CSP.Heterogeneous.FreeSystemGluing.Parented

variable {X Y Z I J : Type} {A : X → Type} (f : Y → X) {p : Z → Y} {boundary : I → Z}
    (C : J → Body (fun y => A (f y)) p boundary) {m : ℕ} (P : System X A m)

set_option maxHeartbeats 1000000 in
theorem code_body_composed_expandedAlternative
    (hC : ∀ j,ExpandedCovering P (fun y => f ((C j).parent y)) (C j).system)
    (j : J) (q : Fin (C j).count) :
    (codeConstraint C (((C j).system.constraint q).mapVariables
      (copyName (A := fun z => A (f (p z))) boundary (fun j => (C j).bundle) j)
      (copyEquiv (A := fun z => A (f (p z))) boundary (fun j => (C j).bundle) j))).ExpandedAlternative
      P (fun z => f (parent C z)) := by
  rw [code_body_constraint C j q]
  exact ((C j).system.constraint q).mapVariables_expandedAlternative
    (p := fun y => f ((C j).parent y)) (q := fun z => f (parent C z))
    _ (copyParentEquiv C j) (fun y => congrArg f (parent_copyName C j y))
    (fun a => copyParentEquiv_readback C j (fun y => a (f y))) P ((hC j).constraint q)

set_option maxHeartbeats 1000000 in
theorem code_background_composed_expandedAlternative {l : ℕ}
    (Q : System Z (fun z => A (f (p z))) l)
    (hQ : ExpandedCovering P (fun z => f (p z)) Q) (q : Fin l) :
    (codeConstraint C ((Q.constraint q).mapVariables Sum.inl (fun _ => Equiv.refl _))).ExpandedAlternative
      P (fun z => f (parent C z)) := by
  change ((Q.constraint q).mapVariables Sum.inl (fun _ => Equiv.refl _)).ExpandedAlternative
    P (fun z => f (parent C z))
  exact (Q.constraint q).mapVariables_expandedAlternative
    (p := fun z => f (p z)) (q := fun z => f (parent C z))
    Sum.inl (fun z => Equiv.refl (A (f (p z)))) (fun _ => rfl) (fun _ _ => rfl) P (hQ.constraint q)

theorem body_composed_expanded
    (hC : ∀ j,ExpandedCovering P (fun y => f ((C j).parent y)) (C j).system) (j : J) :
    ExpandedCovering P (fun z => f (parent C z)) (body C j) := by
  constructor
  intro q
  have hc := List.get_mem
    (bodyConstraints (A := fun z => A (f (p z))) boundary (fun j => (C j).bundle) j) q
  obtain ⟨r,hr⟩ := List.mem_ofFn.mp hc
  change (codeConstraint C
    ((bodyConstraints (A := fun z => A (f (p z))) boundary (fun j => (C j).bundle) j).get q)).ExpandedAlternative P _
  rw [←hr]
  exact code_body_composed_expandedAlternative f C P hC j r

theorem background_composed_expanded [Fintype J]
    (hC : ∀ j,ExpandedCovering P (fun y => f ((C j).parent y)) (C j).system)
    (j : J) {l : ℕ} (Q : System Z (fun z => A (f (p z))) l)
    (hQ : ExpandedCovering P (fun z => f (p z)) Q) :
    ExpandedCovering P (fun z => f (parent C z)) (background C j Q) := by
  constructor
  apply code_background_property C j Q (fun c => c.ExpandedAlternative P (fun z => f (parent C z)))
  · exact code_body_composed_expandedAlternative f C P hC
  · exact code_background_composed_expandedAlternative f C P Q hQ

theorem whole_composed_expanded [Fintype J]
    (hC : ∀ j,ExpandedCovering P (fun y => f ((C j).parent y)) (C j).system)
    (j : J) {l : ℕ} (Q : System Z (fun z => A (f (p z))) l)
    (hQ : ExpandedCovering P (fun z => f (p z)) Q) :
    ExpandedCovering P (fun z => f (parent C z))
      (NativeParallelogram.whole (body C j) (background C j Q)) := by
  constructor
  intro q
  refine Fin.addCases (fun t => ?_) (fun t => ?_) q
  · change ((NativeParallelogram.whole (body C j) (background C j Q)).constraint _).ExpandedAlternative P _
    rw [show (NativeParallelogram.whole (body C j) (background C j Q)).constraint (t.castAdd _)=
      (body C j).constraint t from Fin.addCases_left
        (motive := fun _ => Constraint (Variables C) (fun z => A (f (parent C z))))
        (left := (body C j).constraint) (right := (background C j Q).constraint) t]
    exact (body_composed_expanded f C P hC j).constraint t
  · change ((NativeParallelogram.whole (body C j) (background C j Q)).constraint _).ExpandedAlternative P _
    rw [show (NativeParallelogram.whole (body C j) (background C j Q)).constraint (t.natAdd _)=
      (background C j Q).constraint t from Fin.addCases_right
        (motive := fun _ => Constraint (Variables C) (fun z => A (f (parent C z))))
        (left := (body C j).constraint) (right := (background C j Q).constraint) t]
    exact (background_composed_expanded f C P hC j Q hQ).constraint t

end ImpDichotomy.CSP.Heterogeneous.FreeSystemGluing.Parented
