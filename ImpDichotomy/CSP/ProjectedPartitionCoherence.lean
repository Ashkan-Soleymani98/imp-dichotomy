import ImpDichotomy.CSP.PartitionCoherence
import ImpDichotomy.CSP.FinitePartitionPropagation
import ImpDichotomy.CSP.ScopedFibers

/-!
# Coherent partitions on the actual propagated projection

Every binary edge with both endpoints in the final partitioned variable set
is respected by solutions of the actual projected instance. The propagation
invariant therefore proves solution-label coherence on that projection.
This discharges the coherence premise of the concrete smaller-fiber query
theorems; no cyclic-consistency or maximality premise is needed for this part.
-/

namespace ImpDichotomy.CSP

variable {X D : Type} [DecidableEq X] [DecidableEq D] {t : ℕ}

def rootPartitionState {domains : Domains X D} (root : X)
    (F : FinitePartition (domains root) t) : PartitionState domains t :=
  fun x => if h : x = root then h.symm ▸ some F else none

omit [DecidableEq D] in
theorem rootPartitionState_root {domains : Domains X D} (root : X)
    (F : FinitePartition (domains root) t) : rootPartitionState root F root = some F := by
  simp [rootPartitionState]

omit [DecidableEq D] in
theorem rootPartitionState_aligns {domains : Domains X D} (root : X)
    (F : FinitePartition (domains root) t) (R : Set (X → D)) :
    (rootPartitionState root F).Aligns R root F := by
  intro φ hφ i hi x F' hx
  by_cases h : x = root
  · subst x
    rw [rootPartitionState_root] at hx
    cases Option.some.inj hx
    exact hi
  · simp [rootPartitionState, h] at hx

namespace ScopedInstance

def assignedVariables (P : ScopedInstance X D) (H : PartitionState P.domains t) : Finset X :=
  P.vars.filter (fun x => (H x).isSome)

def assignedProjection (P : ScopedInstance X D) (H : PartitionState P.domains t) : ScopedInstance X D :=
  P.project (P.assignedVariables H)

def projectionAssignments (P : ScopedInstance X D) (H : PartitionState P.domains t) : Set (X → D) :=
  {φ | (fun x : (P.assignedProjection H).vars => φ x.val) ∈ (P.assignedProjection H).Solutions}

omit [DecidableEq X] [DecidableEq D] in
theorem mem_assignedVariables (P : ScopedInstance X D) (H : PartitionState P.domains t)
    (x : X) (hx : x ∈ P.vars) (F : FinitePartition (P.domains x) t) (hF : H x = some F) :
    x ∈ P.assignedVariables H := by
  exact Finset.mem_filter.mpr ⟨hx, by rw [hF]; rfl⟩

def assignedFamily (P : ScopedInstance X D) (H : PartitionState P.domains t) :
    (P.assignedProjection H).PartitionFamily t :=
  fun x => (H x.val).get ((Finset.mem_filter.mp (Finset.mem_inter.mp x.property).2).2)

theorem assignedFamily_state (P : ScopedInstance X D) (H : PartitionState P.domains t)
    (x : (P.assignedProjection H).vars) : H x.val = some (P.assignedFamily H x) :=
  (Option.some_get _).symm

def assignedRoot (P : ScopedInstance X D) (H : PartitionState P.domains t)
    (root : P.vars) (F : FinitePartition (P.domains root.val) t) (hF : H root.val = some F) :
    (P.assignedProjection H).vars :=
  ⟨root.val, Finset.mem_inter.mpr ⟨root.property, P.mem_assignedVariables H root.val root.property F hF⟩⟩

theorem constraintEdge_soundOn_assignedProjection (P : ScopedInstance X D) (hP : P.IsOneConsistent)
    (H : PartitionState P.domains t) (c : ScopedConstraint X D) (hc : c ∈ P.constraints)
    (x y : c.scope) :
    (constraintPartitionEdge P hP c hc x y).SoundOn H (P.projectionAssignments H) := by
  intro Fs Ft hs ht φ hφ
  have hx := P.mem_assignedVariables H x.val (P.scopes_subset c hc x.property) Fs hs
  have hy := P.mem_assignedVariables H y.val (P.scopes_subset c hc y.property) Ft ht
  have hne : (c.scope ∩ P.assignedVariables H).Nonempty :=
    ⟨x.val, Finset.mem_inter.mpr ⟨x.property, hx⟩⟩
  have hmem : c.project P.domains (P.assignedVariables H) ∈ (P.assignedProjection H).constraints :=
    (P.mem_projectedConstraints _ _).mpr ⟨c, hc, hne, rfl⟩
  obtain ⟨u, hu, hadm, heq⟩ :=
    (c.mem_project_table P.domains (P.assignedVariables H) _).mp (hφ.2 _ hmem)
  apply (c.mem_binaryProjection P.domains x y _ _).mpr
  exact ⟨u, hu, hadm, heq ⟨x.val, Finset.mem_inter.mpr ⟨x.property, hx⟩⟩,
    heq ⟨y.val, Finset.mem_inter.mpr ⟨y.property, hy⟩⟩⟩

def extendProjectedAssignment (P : ScopedInstance X D) (H : PartitionState P.domains t)
    (root : (P.assignedProjection H).vars) (φ : (P.assignedProjection H).vars → D) : X → D :=
  fun x => if hx : x ∈ (P.assignedProjection H).vars then φ ⟨x, hx⟩ else φ root

theorem extendProjectedAssignment_mem (P : ScopedInstance X D) (H : PartitionState P.domains t)
    (root : (P.assignedProjection H).vars) (φ : (P.assignedProjection H).vars → D)
    (hφ : φ ∈ (P.assignedProjection H).Solutions) :
    P.extendProjectedAssignment H root φ ∈ P.projectionAssignments H := by
  have heq : (fun x : (P.assignedProjection H).vars => P.extendProjectedAssignment H root φ x.val) = φ := by
    funext x
    simp [extendProjectedAssignment, x.property]
  change (fun x : (P.assignedProjection H).vars => P.extendProjectedAssignment H root φ x.val) ∈
    (P.assignedProjection H).Solutions
  rw [heq]
  exact hφ

theorem assignedFamily_coherent (P : ScopedInstance X D) (H : PartitionState P.domains t)
    (root : P.vars) (F : FinitePartition (P.domains root.val) t) (hF : H root.val = some F)
    (halign : H.Aligns (P.projectionAssignments H) root.val F) :
    (P.assignedProjection H).CoherentPartitionFamily (P.assignedFamily H) (P.assignedRoot H root F hF) := by
  let r := P.assignedRoot H root F hF
  have hFr : P.assignedFamily H r = F :=
    Option.some.inj ((P.assignedFamily_state H r).symm.trans hF)
  intro φ hφ x
  let ψ := P.extendProjectedAssignment H r φ
  have hψ : ψ ∈ P.projectionAssignments H := P.extendProjectedAssignment_mem H r φ hφ
  have har : φ r ∈ P.domains root.val := hφ.1 r
  let i := F.classOf (φ r) har
  have hroot : ψ root.val ∈ F.blocks i := by
    have hrmem : root.val ∈ (P.assignedProjection H).vars := r.property
    simp only [ψ, extendProjectedAssignment, dif_pos hrmem]
    exact F.mem_classOf (φ r) har
  have hx := halign ψ hψ i hroot x.val (P.assignedFamily H x) (P.assignedFamily_state H x)
  have hclass : (P.assignedFamily H x).classOf (φ x) (hφ.1 x) = i := by
    apply FinitePartition.classOf_eq
    simpa [ψ, extendProjectedAssignment, x.property] using hx
  change (P.assignedFamily H x).classOf (φ x) (hφ.1 x) =
    (P.assignedFamily H r).classOf (φ r) (hφ.1 r)
  rw [hFr]
  exact hclass

end ScopedInstance

section Numbered

variable {n : ℕ}

def propagatedPartitionState (P : ScopedInstance (Fin n) D) (hP : P.IsOneConsistent)
    (root : P.vars) (F : FinitePartition (P.domains root.val) t) : PartitionState P.domains t :=
  (stabilizeActualPartitions P hP (rootPartitionState root.val F)).state

theorem propagatedPartitionState_root (P : ScopedInstance (Fin n) D) (hP : P.IsOneConsistent)
    (root : P.vars) (F : FinitePartition (P.domains root.val) t) :
    propagatedPartitionState P hP root F root.val = some F :=
  stabilizeActualPartitions_extends P hP _ root.val F (rootPartitionState_root root.val F)

theorem propagatedPartitionState_aligns (P : ScopedInstance (Fin n) D) (hP : P.IsOneConsistent)
    (root : P.vars) (F : FinitePartition (P.domains root.val) t) :
    (propagatedPartitionState P hP root F).Aligns
      (P.projectionAssignments (propagatedPartitionState P hP root F)) root.val F := by
  apply stabilizePartitions_aligns (actualPartitionEdges P hP) (rootPartitionState root.val F)
    (rootPartitionState_aligns _ _ _)
  intro e he
  obtain ⟨c, hc, he⟩ := List.mem_flatMap.mp he
  obtain ⟨x, hx, he⟩ := List.mem_flatMap.mp he
  obtain ⟨y, hy, rfl⟩ := List.mem_map.mp he
  exact P.constraintEdge_soundOn_assignedProjection hP _ c.val c.property x y

/-- An unconditional coherence certificate for the actual propagated
projection, ready for the smaller-fiber query correctness theorems. -/
theorem propagatedPartitionFamily_coherent (P : ScopedInstance (Fin n) D) (hP : P.IsOneConsistent)
    (root : P.vars) (F : FinitePartition (P.domains root.val) t) :
    let H := propagatedPartitionState P hP root F
    (P.assignedProjection H).CoherentPartitionFamily (P.assignedFamily H)
      (P.assignedRoot H root F (propagatedPartitionState_root P hP root F)) :=
  P.assignedFamily_coherent _ root F (propagatedPartitionState_root P hP root F)
    (propagatedPartitionState_aligns P hP root F)

end Numbered

end ImpDichotomy.CSP
