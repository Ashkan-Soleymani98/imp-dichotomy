import ImpDichotomy.CSP.ScopedConstraintLinks
import ImpDichotomy.CSP.ScopedCyclePaths
import ImpDichotomy.CSP.ProjectedPartitionCoherence

/-!
# Actual root-to-variable path witnesses for propagated partitions

Every partition added by the executable loop is transported along an actual
constraint path from the root. The path sends each labelled root block into
the corresponding propagated block. Combined with cycle consistency, the
path-relation uniqueness theorem identifies these blocks with transport along
any other actual path defining a partition.
-/

namespace ImpDichotomy.CSP

variable {n t : ℕ} {D : Type} [DecidableEq D]

def PartitionState.PathWitnessed (P : ScopedInstance (Fin n) D) (root : P.vars)
    (Froot : FinitePartition (P.domains root.val) t) (s : PartitionState P.domains t) : Prop :=
  ∀ x F, s x = some F → ∃ hx : x ∈ P.vars,
    ∃ path : ConstraintPath P.codedInstance root ⟨x, hx⟩,
      ∀ i a, a ∈ Froot.blocks i → ∀ b, path.Supports P.codedDomains a b → b ∈ F.blocks i

theorem rootPartitionState_pathWitnessed (P : ScopedInstance (Fin n) D) (root : P.vars)
    (F : FinitePartition (P.domains root.val) t) : (rootPartitionState root.val F).PathWitnessed P root F := by
  intro x F' hx
  by_cases h : x = root.val
  · subst x
    rw [rootPartitionState_root] at hx
    cases Option.some.inj hx
    refine ⟨root.property, .nil root, ?_⟩
    intro i a ha b hab
    exact hab.1 ▸ ha
  · simp [rootPartitionState, h] at hx

theorem apply_transfer_pathWitnessed {P : ScopedInstance (Fin n) D} {root : P.vars}
    {Froot : FinitePartition (P.domains root.val) t} {s : PartitionState P.domains t}
    (e : PartitionEdge P.domains) (hreal : e.RealizedBy P)
    (F : FinitePartition (P.domains e.source) t) (hs : s e.source = some F)
    (ht : s e.target = none) (hcheck : e.check F = true) (hw : s.PathWitnessed P root Froot) :
    (applyPartitionUpdate (⟨e.target, e.transfer F hcheck, ht⟩ : PartitionUpdate s)).PathWitnessed P root Froot := by
  intro x F' hx
  by_cases hxt : x = e.target
  · subst x
    rw [applyPartitionUpdate_target] at hx
    cases Option.some.inj hx
    obtain ⟨hsource, path, hpath⟩ := hw e.source F hs
    obtain ⟨hs', ht', link, hlink⟩ := hreal
    refine ⟨ht', path.append (.cons link (.nil _)), ?_⟩
    intro i a ha b hab
    obtain ⟨c, hac, hcb⟩ := (path.supports_append_iff _ a b).mp hab
    obtain ⟨d, hcd, hdb, hd⟩ := hcb
    subst d
    exact (mem_partitionImages F e.relation i b).mpr ⟨c, hpath i a ha c hac, (hlink c b).mp hcd⟩
  · rw [applyPartitionUpdate_other _ hxt] at hx
    exact hw x F' hx

theorem edgePartitionUpdate_pathWitnessed {P : ScopedInstance (Fin n) D} {root : P.vars}
    {Froot : FinitePartition (P.domains root.val) t} {s : PartitionState P.domains t}
    (e : PartitionEdge P.domains) (hreal : e.RealizedBy P) (hw : s.PathWitnessed P root Froot)
    (u : PartitionUpdate s) (hu : edgePartitionUpdate e s = some u) :
    (applyPartitionUpdate u).PathWitnessed P root Froot := by
  unfold edgePartitionUpdate at hu
  cases hs : s e.source with
  | none => simp only [hs] at hu; cases hu
  | some F =>
      simp only [hs] at hu
      split_ifs at hu with htarget hcheck
      cases Option.some.inj hu
      exact apply_transfer_pathWitnessed e hreal F hs _ hcheck hw

theorem findPartitionUpdate_pathWitnessed {P : ScopedInstance (Fin n) D} {root : P.vars}
    {Froot : FinitePartition (P.domains root.val) t} {s : PartitionState P.domains t}
    (edges : List (PartitionEdge P.domains)) (hreal : ∀ e ∈ edges, e.RealizedBy P)
    (hw : s.PathWitnessed P root Froot) (u : PartitionUpdate s)
    (hu : findPartitionUpdate edges s = some u) : (applyPartitionUpdate u).PathWitnessed P root Froot := by
  induction edges with
  | nil => simp [findPartitionUpdate] at hu
  | cons e es ih =>
      cases he : edgePartitionUpdate e s with
      | some v =>
          have hv : v = u := Option.some.inj (by simpa [findPartitionUpdate, he] using hu)
          subst v
          exact edgePartitionUpdate_pathWitnessed e (hreal e (by simp)) hw u he
      | none =>
          exact ih (fun e' he' => hreal e' (List.mem_cons_of_mem _ he'))
            (by simpa [findPartitionUpdate, he] using hu)

theorem propagatePartitionState_pathWitnessed {P : ScopedInstance (Fin n) D} {root : P.vars}
    {Froot : FinitePartition (P.domains root.val) t}
    (edges : List (PartitionEdge P.domains)) (hreal : ∀ e ∈ edges, e.RealizedBy P)
    (fuel : ℕ) (s : PartitionState P.domains t) (hw : s.PathWitnessed P root Froot) :
    (propagatePartitionState edges fuel s).state.PathWitnessed P root Froot := by
  induction fuel generalizing s with
  | zero => exact hw
  | succ fuel ih =>
      cases hu : findPartitionUpdate edges s with
      | none => simpa [propagatePartitionState, hu] using hw
      | some u =>
          simpa [propagatePartitionState, hu] using
            ih (applyPartitionUpdate u) (findPartitionUpdate_pathWitnessed edges hreal hw u hu)

theorem propagatedPartitionState_pathWitnessed (P : ScopedInstance (Fin n) D) (hP : P.IsOneConsistent)
    (root : P.vars) (F : FinitePartition (P.domains root.val) t) :
    (propagatedPartitionState P hP root F).PathWitnessed P root F :=
  propagatePartitionState_pathWitnessed (actualPartitionEdges P hP) (actualPartitionEdges_realized P hP)
    _ _ (rootPartitionState_pathWitnessed P root F)

theorem propagatedPartition_unique_transport (P : ScopedInstance (Fin n) D) (hP : P.IsOneConsistent)
    (hcycle : P.IsCycleConsistent) (root x : P.vars)
    (F : FinitePartition (P.domains root.val) t) (G H : FinitePartition (P.domains x.val) t)
    (hG : propagatedPartitionState P hP root F x.val = some G)
    (q : ConstraintPath P.codedInstance root x)
    (hq : ∀ i a, a ∈ F.blocks i → ∀ b, q.Supports P.codedDomains a b → b ∈ H.blocks i) : G = H := by
  obtain ⟨hx, path, hpath⟩ := propagatedPartitionState_pathWitnessed P hP root F x.val G hG
  exact transported_partitions_unique hcycle F G H path q hpath hq

end ImpDichotomy.CSP
