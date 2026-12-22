import ImpDichotomy.CSP.ScopedInstance
import ImpDichotomy.CSP.Partitions

/-!
# Projected subinstances and finite irreducibility data

Definitions of fragmented, linked and irreducible follow Zhuk Section 3.6.
Projected subinstances have actual finite projected tables and unchanged
current domains. A subdirect constraint gives an actual binary projection
along which the checked finite partition-transfer program can operate.
The final CheckIrreducibility theorem, including maximal-congruence selection
and recursive smaller-domain correctness, is not asserted here.
-/

namespace ImpDichotomy.CSP

variable {X D : Type} [DecidableEq X] [DecidableEq D]

namespace ScopedConstraint

def binaryProjection (c : ScopedConstraint X D) (domains : Domains X D) (x y : c.scope) :
    Finset (D × D) := (c.admissibleTable domains).image (fun a => (a x, a y))

omit [DecidableEq X] in
theorem mem_binaryProjection (c : ScopedConstraint X D) (domains : Domains X D)
    (x y : c.scope) (a b : D) :
    (a, b) ∈ c.binaryProjection domains x y ↔
      ∃ u ∈ c.table, c.Admissible domains u ∧ u x = a ∧ u y = b := by
  simp only [binaryProjection, Finset.mem_image, mem_admissibleTable, Prod.mk.injEq]
  aesop

omit [DecidableEq X] in
theorem binaryProjection_contained (c : ScopedConstraint X D) (domains : Domains X D)
    (x y : c.scope) (ab : D × D) (hab : ab ∈ c.binaryProjection domains x y) :
    ab.1 ∈ domains x.val ∧ ab.2 ∈ domains y.val := by
  obtain ⟨u, hu, hadm, hux, huy⟩ := (c.mem_binaryProjection domains x y ab.1 ab.2).mp hab
  exact ⟨hux ▸ hadm x, huy ▸ hadm y⟩

def IsSubdirect (c : ScopedConstraint X D) (domains : Domains X D) : Prop :=
  ∀ x : c.scope, ∀ a ∈ domains x.val, ∃ u ∈ c.table, c.Admissible domains u ∧ u x = a

omit [DecidableEq X] in
theorem binaryProjection_leftTotal (c : ScopedConstraint X D) (domains : Domains X D)
    (hc : c.IsSubdirect domains) (x y : c.scope) (a : D) (ha : a ∈ domains x.val) :
    ∃ b, (a, b) ∈ c.binaryProjection domains x y := by
  obtain ⟨u, hu, hadm, hux⟩ := hc x a ha
  exact ⟨u y, (c.mem_binaryProjection domains x y a (u y)).mpr ⟨u, hu, hadm, hux, rfl⟩⟩

omit [DecidableEq X] in
theorem binaryProjection_rightTotal (c : ScopedConstraint X D) (domains : Domains X D)
    (hc : c.IsSubdirect domains) (x y : c.scope) (b : D) (hb : b ∈ domains y.val) :
    ∃ a, (a, b) ∈ c.binaryProjection domains x y := by
  obtain ⟨u, hu, hadm, huy⟩ := hc y b hb
  exact ⟨u x, (c.mem_binaryProjection domains x y (u x) b).mpr ⟨u, hu, hadm, rfl, huy⟩⟩

end ScopedConstraint

namespace ScopedInstance

def IsOneConsistent (P : ScopedInstance X D) : Prop :=
  ∀ c ∈ P.constraints, c.IsSubdirect P.domains

/-- One actual constraint-table step on variable/value pairs. Endpoints in
the same constraint share one admissible tuple. -/
def ValueStep (P : ScopedInstance X D) (u v : X × D) : Prop :=
  ∃ c ∈ P.constraints, ∃ x y : c.scope,
    x.val = u.1 ∧ y.val = v.1 ∧ (u.2, v.2) ∈ c.binaryProjection P.domains x y

omit [DecidableEq X] in
theorem valueStep_symm (P : ScopedInstance X D) {u v : X × D} (h : P.ValueStep u v) :
    P.ValueStep v u := by
  obtain ⟨c, hc, x, y, hx, hy, hxy⟩ := h
  obtain ⟨a, ha, hadm, hax, hay⟩ := (c.mem_binaryProjection P.domains x y u.2 v.2).mp hxy
  exact ⟨c, hc, y, x, hy, hx,
    (c.mem_binaryProjection P.domains y x v.2 u.2).mpr ⟨a, ha, hadm, hay, hax⟩⟩

def ValueConnected (P : ScopedInstance X D) : (X × D) → (X × D) → Prop :=
  Relation.ReflTransGen P.ValueStep

omit [DecidableEq X] in
theorem valueConnected_symm (P : ScopedInstance X D) {u v : X × D}
    (h : P.ValueConnected u v) : P.ValueConnected v u := by
  induction h with
  | refl => exact .refl
  | @tail v w huv hvw ih => exact (Relation.ReflTransGen.single (P.valueStep_symm hvw)).trans ih

def IsLinked (P : ScopedInstance X D) : Prop :=
  ∀ x, P.Occurs x → ∀ a ∈ P.domains x, ∀ b ∈ P.domains x,
    P.ValueConnected (x, a) (x, b)

/-- Every constraint is an actual current-domain projection of one original
constraint. Distinct constraints may retain distinct subsets of variables. -/
def IsProjectedSubinstance (Q P : ScopedInstance X D) : Prop :=
  Q.vars ⊆ P.vars ∧ (∀ x ∈ Q.vars, Q.domains x = P.domains x) ∧
    ∀ c' ∈ Q.constraints, ∃ c ∈ P.constraints, ∃ A : Finset X, c.project P.domains A = c'

theorem project_isProjectedSubinstance (P : ScopedInstance X D) (A : Finset X) :
    (P.project A).IsProjectedSubinstance P := by
  refine ⟨Finset.inter_subset_left, fun _ _ => rfl, ?_⟩
  intro c' hc'
  obtain ⟨c, hc, hne, heq⟩ := (P.mem_projectedConstraints A c').mp hc'
  exact ⟨c, hc, A, heq⟩

def subinstanceAssignment (Q P : ScopedInstance X D) (h : Q.IsProjectedSubinstance P)
    (φ : P.vars → D) : Q.vars → D := fun x => φ ⟨x.val, h.1 x.property⟩

theorem projectedSubinstance_preserves_solution (Q P : ScopedInstance X D)
    (h : Q.IsProjectedSubinstance P) {φ : P.vars → D} (hφ : φ ∈ P.Solutions) :
    Q.subinstanceAssignment P h φ ∈ Q.Solutions := by
  constructor
  · intro x
    rw [h.2.1 x.val x.property]
    exact hφ.1 _
  · intro c' hc'
    obtain ⟨c, hc, A, rfl⟩ := h.2.2 c' hc'
    apply (c.mem_project_table P.domains A _).mpr
    exact ⟨_, hφ.2 c hc, fun x => hφ.1 _, fun _ => rfl⟩

def IsIrreducible (P : ScopedInstance X D) : Prop :=
  ∀ Q : ScopedInstance X D, Q.IsProjectedSubinstance P →
    Q.IsFragmented ∨ Q.IsLinked ∨ Q.HasSubdirectSolutions

end ScopedInstance

/-- A concrete subdirect binary table between two current domains. -/
structure PartitionEdge (domains : Domains X D) where
  source : X
  target : X
  relation : Finset (D × D)
  contained : ∀ ab ∈ relation, ab.1 ∈ domains source ∧ ab.2 ∈ domains target
  leftTotal : ∀ a ∈ domains source, ∃ b, (a, b) ∈ relation
  rightTotal : ∀ b ∈ domains target, ∃ a, (a, b) ∈ relation

def constraintPartitionEdge (P : ScopedInstance X D) (hP : P.IsOneConsistent)
    (c : ScopedConstraint X D) (hc : c ∈ P.constraints) (x y : c.scope) : PartitionEdge P.domains where
  source := x.val
  target := y.val
  relation := c.binaryProjection P.domains x y
  contained := c.binaryProjection_contained P.domains x y
  leftTotal := c.binaryProjection_leftTotal P.domains (hP c hc) x y
  rightTotal := c.binaryProjection_rightTotal P.domains (hP c hc) x y

namespace PartitionEdge

variable {domains : Domains X D} {t : ℕ}

def check (e : PartitionEdge domains) (F : FinitePartition (domains e.source) t) : Bool :=
  partitionImagesDisjointCheck F e.relation

def transfer (e : PartitionEdge domains) (F : FinitePartition (domains e.source) t)
    (h : e.check F = true) : FinitePartition (domains e.target) t :=
  pushPartition F e.relation e.contained e.leftTotal e.rightTotal h

omit [DecidableEq X] in
theorem transfer_pair_sameClass (e : PartitionEdge domains)
    (F : FinitePartition (domains e.source) t) (h : e.check F = true)
    {a b : D} (hab : (a, b) ∈ e.relation) :
    F.classOf a (e.contained _ hab).1 =
      (e.transfer F h).classOf b (e.contained _ hab).2 :=
  pushPartition_pair_sameClass F e.relation e.contained e.leftTotal e.rightTotal h hab

omit [DecidableEq X] in
theorem transfer_fiber_smaller (e : PartitionEdge domains)
    (F : FinitePartition (domains e.source) t) (h : e.check F = true)
    (ht : 2 ≤ t) (i : Fin t) : ((e.transfer F h).blocks i).card < (domains e.target).card :=
  FinitePartition.block_card_lt _ ht i

end PartitionEdge

end ImpDichotomy.CSP
