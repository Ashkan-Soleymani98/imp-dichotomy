import ImpDichotomy.CSP.NativeParallelogramNameEquivalences
import ImpDichotomy.CSP.NativeParallelogramDomains
import ImpDichotomy.CSP.NativeVariableEquivalences

/-!
# Exact solutions under literal three-copy variable renaming

The two free copies and each internal copy use the displayed copied-name
bijection. Typed carrier casts preserve their physical values. Both
directions below transport actual assignments and every actual body and
background row, including empty and nullary systems.
-/

namespace ImpDichotomy.CSP.Heterogeneous.NativeParallelogram

variable {X Y D : Type} [DecidableEq X] [DecidableEq Y]
    {A : X → Finset D} {m l : ℕ}

private theorem castValue_val {x y : X} (h : x=y) (a : (A x : Set D)) :
    (castValue (A := fun x => (A x : Set D)) h a).val=a.val := by cases h; rfl

private theorem rowRead_val (free : Finset X) (S : Set free)
    [DecidablePred (fun i => i∈S)] (r : Fin 3)
    (t : ∀ z,(A (parent free z) : Set D)) (x : X) :
    (rowRead (A := fun x => (A x : Set D)) free S r t x).val=(t (copyName free S r x)).val :=
  castValue_val (parent_copyName free S r x) _

private theorem backgroundRead_val (free : Finset X)
    (t : ∀ z,(A (parent free z) : Set D)) (x : X) :
    (backgroundRead (A := fun x => (A x : Set D)) free t x).val=(t (backgroundName free x)).val :=
  castValue_val (parent_backgroundName free x) _

def copiedAssignmentForward (e : X≃Y) (free : Finset X)
    (t : ∀ z,(A (parent free z) : Set D)) :
    ∀ z,(A (e.symm (parent (free.map e.toEmbedding) z)) : Set D) := fun z =>
  ⟨(t ((copiedNameEquiv e free).symm z)).val,by
    rw [parent_copiedNameEquiv_symm]
    exact (t ((copiedNameEquiv e free).symm z)).property⟩

def copiedAssignmentBackward (e : X≃Y) (free : Finset X)
    (t : ∀ z,(A (e.symm (parent (free.map e.toEmbedding) z)) : Set D)) :
    ∀ z,(A (parent free z) : Set D) := fun z =>
  ⟨(t (copiedNameEquiv e free z)).val,by
    have h := (t (copiedNameEquiv e free z)).property
    simpa only [parent_copiedNameEquiv,e.symm_apply_apply] using h⟩

private theorem row_forward (e : X≃Y) (free : Finset X) (S : Set free)
    [DecidablePred (fun i => i∈S)] (r : Fin 3)
    (t : ∀ z,(A (parent free z) : Set D)) :
    Constraint.renameAssignment (A := fun x => (A x : Set D)) e.symm e e.symm_apply_apply
      (rowRead (A := fun y => (A (e.symm y) : Set D))
        (free.map e.toEmbedding) (transportedCorners e free S) r
        (copiedAssignmentForward e free t)) =
      rowRead (A := fun x => (A x : Set D)) free S r t := by
  funext x
  apply Subtype.ext
  simp only [Constraint.renameAssignment,castValue_val]
  rw [rowRead_val (A := fun y => A (e.symm y)),rowRead_val]
  change (t ((copiedNameEquiv e free).symm
    (copyName (free.map e.toEmbedding) (transportedCorners e free S) r (e x)))).val = _
  rw [←copyName_copiedNameEquiv,Equiv.symm_apply_apply]

private theorem background_forward (e : X≃Y) (free : Finset X)
    (t : ∀ z,(A (parent free z) : Set D)) :
    Constraint.renameAssignment (A := fun x => (A x : Set D)) e.symm e e.symm_apply_apply
      (backgroundRead (A := fun y => (A (e.symm y) : Set D))
        (free.map e.toEmbedding) (copiedAssignmentForward e free t)) =
      backgroundRead (A := fun x => (A x : Set D)) free t := by
  funext x
  apply Subtype.ext
  simp only [Constraint.renameAssignment,castValue_val]
  rw [backgroundRead_val (A := fun y => A (e.symm y)),backgroundRead_val]
  change (t ((copiedNameEquiv e free).symm
    (backgroundName (free.map e.toEmbedding) (e x)))).val = _
  rw [←backgroundName_copiedNameEquiv,Equiv.symm_apply_apply]

private theorem row_backward (e : X≃Y) (free : Finset X) (S : Set free)
    [DecidablePred (fun i => i∈S)] (r : Fin 3)
    (t : ∀ z,(A (e.symm (parent (free.map e.toEmbedding) z)) : Set D)) :
    Constraint.renameAssignment (A := fun x => (A x : Set D)) e.symm e e.symm_apply_apply
      (rowRead (A := fun y => (A (e.symm y) : Set D))
        (free.map e.toEmbedding) (transportedCorners e free S) r t) =
      rowRead (A := fun x => (A x : Set D)) free S r (copiedAssignmentBackward e free t) := by
  funext x
  apply Subtype.ext
  simp only [Constraint.renameAssignment,castValue_val]
  rw [rowRead_val (A := fun y => A (e.symm y)),rowRead_val]
  change _ = (t (copiedNameEquiv e free (copyName free S r x))).val
  rw [copyName_copiedNameEquiv]

private theorem background_backward (e : X≃Y) (free : Finset X)
    (t : ∀ z,(A (e.symm (parent (free.map e.toEmbedding) z)) : Set D)) :
    Constraint.renameAssignment (A := fun x => (A x : Set D)) e.symm e e.symm_apply_apply
      (backgroundRead (A := fun y => (A (e.symm y) : Set D)) (free.map e.toEmbedding) t) =
      backgroundRead (A := fun x => (A x : Set D)) free (copiedAssignmentBackward e free t) := by
  funext x
  apply Subtype.ext
  simp only [Constraint.renameAssignment,castValue_val]
  rw [backgroundRead_val (A := fun y => A (e.symm y)),backgroundRead_val]
  change _ = (t (copiedNameEquiv e free (backgroundName free x))).val
  rw [backgroundName_copiedNameEquiv]

theorem replacement_rename_restricted_solutions_nonempty_iff
    (U : System X (fun x => (A x : Set D)) m)
    (V : System X (fun x => (A x : Set D)) l) (e : X≃Y)
    (B : X→Finset D) (free : Finset X) (S : Set free)
    [DecidablePred (fun i => i∈S)] :
    ((replacement (U.renameVariables e) (V.renameVariables e)
      (free.map e.toEmbedding) (transportedCorners e free S)).restrictedSolutions
      (fun z => {a : (A (e.symm (parent (free.map e.toEmbedding) z)) : Set D) |
        a.val∈B (e.symm (parent (free.map e.toEmbedding) z))})).Nonempty ↔
    ((replacement U V free S).restrictedSolutions
      (fun z => {a : (A (parent free z) : Set D) | a.val∈B (parent free z)})).Nonempty := by
  constructor
  · rintro ⟨t,ht,hB⟩
    obtain ⟨hU,hV⟩ := (solutions_iff (U.renameVariables e) (V.renameVariables e)
      (free.map e.toEmbedding) (transportedCorners e free S) t).mp ht
    refine ⟨copiedAssignmentBackward e free t,?_,?_⟩
    · apply (solutions_iff U V free S _).mpr
      constructor
      · intro r j
        have h := ((U.constraint j).renamed_satisfies_iff e.symm e e.symm_apply_apply _).mp (hU r j)
        rwa [row_backward] at h
      · intro j
        have h := ((V.constraint j).renamed_satisfies_iff e.symm e e.symm_apply_apply _).mp (hV j)
        rwa [background_backward] at h
    · intro z
      have h := hB (copiedNameEquiv e free z)
      simpa only [copiedAssignmentBackward,parent_copiedNameEquiv,e.symm_apply_apply] using h
  · rintro ⟨t,ht,hB⟩
    obtain ⟨hU,hV⟩ := (solutions_iff U V free S t).mp ht
    refine ⟨copiedAssignmentForward e free t,?_,?_⟩
    · apply (solutions_iff (U.renameVariables e) (V.renameVariables e)
        (free.map e.toEmbedding) (transportedCorners e free S) _).mpr
      constructor
      · intro r j
        apply ((U.constraint j).renamed_satisfies_iff e.symm e e.symm_apply_apply _).mpr
        rw [row_forward]
        exact hU r j
      · intro j
        apply ((V.constraint j).renamed_satisfies_iff e.symm e e.symm_apply_apply _).mpr
        rw [background_forward]
        exact hV j
    · intro z
      have h := hB ((copiedNameEquiv e free).symm z)
      simpa only [copiedAssignmentForward,parent_copiedNameEquiv_symm] using h

end ImpDichotomy.CSP.Heterogeneous.NativeParallelogram
