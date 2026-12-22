import ImpDichotomy.CSP.PartitionPathWitnesses
import ImpDichotomy.CSP.ScopedProjectionPaths
import ImpDichotomy.CSP.ScopedVariablePaths
import ImpDichotomy.CSP.PathPartitionTransport
import ImpDichotomy.CSP.ScopedFibers

/-!
# Coverage of projected obstructions by actual partition propagation

The witness's domains outside its variable set are normalized to the original
domain function; this leaves all current-variable semantics unchanged. Its
linked-invariant root partition transports along every witness path. Cycle
consistency identifies that transport with every partition actually produced
by the executable original-instance loop. Saturation therefore cannot stop
before a witness neighbour has been assigned a partition.
-/

namespace ImpDichotomy.CSP

def ConstraintPath.changeEndpoints {X D : Type} {Γ : Language D} {P : Instance Γ X}
    {x y x' y' : X} (path : ConstraintPath P x y) (hx : x = x') (hy : y = y') :
    ConstraintPath P x' y' := by
  cases hx
  cases hy
  exact path

theorem ConstraintPath.supports_changeEndpoints_iff {X D : Type} {Γ : Language D} {P : Instance Γ X}
    {x y x' y' : X} (path : ConstraintPath P x y) (hx : x = x') (hy : y = y')
    (domains : Domains X D) (a b : D) :
    (path.changeEndpoints hx hy).Supports domains a b ↔ path.Supports domains a b := by
  cases hx
  cases hy
  rfl

variable {n t : ℕ} {D : Type} [DecidableEq D]

theorem propagated_known_across_projected_link
    (P Qraw : ScopedInstance (Fin n) D) (hproj : Qraw.IsProjectedSubinstance P)
    (hcycle : P.IsCycleConsistent) (root current target : Qraw.vars)
    (F : FinitePartition (P.domains root.val) t)
    (hlinked : ∀ i a, a ∈ F.blocks i → ∀ b,
      LinkedByPaths (Qraw.withDomains P.domains).codedInstance (Qraw.withDomains P.domains).codedDomains root a b →
        b ∈ F.blocks i)
    (headPath : ConstraintPath (Qraw.withDomains P.domains).codedInstance root current)
    (link : ConstraintLink (Qraw.withDomains P.domains).codedInstance current target)
    (hknown : (propagatedPartitionState P hcycle.oneConsistent
      (Qraw.embeddedVariable P hproj root) F current.val).isSome) :
    (propagatedPartitionState P hcycle.oneConsistent
      (Qraw.embeddedVariable P hproj root) F target.val).isSome := by
  let Q := Qraw.withDomains P.domains
  have hQ : Q.IsProjectedSubinstance P := ⟨hproj.1, fun _ _ => rfl, hproj.2.2⟩
  have honeQ : Q.IsOneConsistent := Q.projectedSubinstance_oneConsistent P hQ hcycle.oneConsistent
  have honeCodeQ : IsOneConsistent Q.codedInstance Q.codedDomains := Q.coded_oneConsistent_iff.mpr honeQ
  let H := propagatedPartitionState P hcycle.oneConsistent (Qraw.embeddedVariable P hproj root) F
  obtain ⟨c', hc', u, v, hux, hvy, hlink⟩ := Q.exists_scopedConstraint_of_link link
  obtain ⟨c, hc, A, rfl⟩ := hQ.2.2 c' hc'
  let u' : c.scope := ⟨u.val, (Finset.mem_inter.mp u.property).1⟩
  let v' : c.scope := ⟨v.val, (Finset.mem_inter.mp v.property).1⟩
  let uq : Q.vars := ⟨u.val, Q.scopes_subset _ hc' u.property⟩
  let vq : Q.vars := ⟨v.val, Q.scopes_subset _ hc' v.property⟩
  have huq : uq = current := Subtype.ext hux
  have hvq : vq = target := Subtype.ext hvy
  let prefixU := headPath.changeEndpoints rfl huq.symm
  let linkUV := link.changeEndpoints huq.symm hvq.symm
  let R := c.binaryProjection P.domains u' v'
  have hlinkR (a b : D) : linkUV.Supports Q.codedDomains a b ↔ (a, b) ∈ R := by
    rw [ConstraintLink.supports_changeEndpoints_iff, hlink a b]
    exact Eq.to_iff (congrArg (fun r => (a, b) ∈ r) (c.project_binaryProjection P.domains A u v))
  have hknownU : (H u.val).isSome := by
    change (propagatedPartitionState P hcycle.oneConsistent
      (Qraw.embeddedVariable P hproj root) F u.val).isSome
    rw [hux]
    exact hknown
  cases hs : H u.val with
  | none => simp only [hs, Option.isSome_none, Bool.false_eq_true] at hknownU
  | some Fs =>
      let G := transportPathPartition honeCodeQ prefixU F hlinked
      obtain ⟨originalPrefix, hprefix⟩ := Q.exists_lifted_path P hQ prefixU
      have hFs : Fs = G := by
        apply propagatedPartition_unique_transport P hcycle.oneConsistent hcycle
          (Qraw.embeddedVariable P hproj root) (Q.embeddedVariable P hQ uq) F Fs G hs originalPrefix
        intro i a ha b hab
        exact transportPathPartition_labels honeCodeQ prefixU F hlinked i a ha b ((hprefix a b).mpr hab)
      let fullPath := prefixU.append (.cons linkUV (.nil vq))
      let K := transportPathPartition honeCodeQ fullPath F hlinked
      have hsub (i : Fin t) : partitionImages Fs R i ⊆ K.blocks i := by
        rw [hFs]
        intro b hb
        obtain ⟨a, ha, hab⟩ := (mem_partitionImages G R i b).mp hb
        change a ∈ partitionImages F (prefixU.endpointTable Q.codedDomains) i at ha
        obtain ⟨z, hz, hza⟩ := (mem_partitionImages F _ i a).mp ha
        have hp := (prefixU.mem_endpointTable z a).mp hza
        have hl := (hlinkR a b).mpr hab
        apply transportPathPartition_labels honeCodeQ fullPath F hlinked i z hz b
        exact hp.append ⟨b, hl, rfl, hl.endpoints.2⟩
      have hcheck : partitionImagesDisjointCheck Fs R = true := by
        apply (partitionImagesDisjointCheck_iff _ _).mpr
        intro i j hij
        apply Finset.disjoint_left.mpr
        intro b hbi hbj
        exact (Finset.disjoint_left.mp (K.disjoint hij)) (hsub i hbi) (hsub j hbj)
      have htarget : (H v.val).isSome := by
        cases ht : H v.val with
        | some Ft => simp
        | none =>
            have hfalse := stabilizeActualPartitions_saturated P hcycle.oneConsistent
              (rootPartitionState (Qraw.embeddedVariable P hproj root).val F) c hc u' v' Fs hs ht
            change partitionImagesDisjointCheck Fs R = false at hfalse
            rw [hfalse] at hcheck
            contradiction
      change (H target.val).isSome
      rw [← hvy]
      exact htarget

theorem propagated_known_along_projected_path
    (P Qraw : ScopedInstance (Fin n) D) (hproj : Qraw.IsProjectedSubinstance P)
    (hcycle : P.IsCycleConsistent) (root y : Qraw.vars)
    (F : FinitePartition (P.domains root.val) t)
    (hlinked : ∀ i a, a ∈ F.blocks i → ∀ b,
      LinkedByPaths (Qraw.withDomains P.domains).codedInstance (Qraw.withDomains P.domains).codedDomains root a b →
        b ∈ F.blocks i)
    (path : ConstraintPath (Qraw.withDomains P.domains).codedInstance root y) :
    (propagatedPartitionState P hcycle.oneConsistent
      (Qraw.embeddedVariable P hproj root) F y.val).isSome := by
  let H := propagatedPartitionState P hcycle.oneConsistent (Qraw.embeddedVariable P hproj root) F
  have walk {x y : Qraw.vars}
      (rest : ConstraintPath (Qraw.withDomains P.domains).codedInstance x y) :
      ∀ headPath : ConstraintPath (Qraw.withDomains P.domains).codedInstance root x,
        (H x.val).isSome → (H y.val).isSome := by
    induction rest with
    | nil x => intro headPath hx; exact hx
    | cons link rest ih =>
        intro headPath hx
        have hz := propagated_known_across_projected_link P Qraw hproj hcycle root _ _ F hlinked headPath link hx
        exact ih (headPath.append (.cons link (.nil _))) hz
  apply walk path (.nil root)
  have hr : H root.val = some F :=
    propagatedPartitionState_root P hcycle.oneConsistent (Qraw.embeddedVariable P hproj root) F
  rw [hr]
  rfl

/-- Every occurring variable of a nonfragmented projected witness is covered
by the actual original-instance partition loop. -/
theorem propagated_covers_nonfragmented_projection
    (P Qraw : ScopedInstance (Fin n) D) (hproj : Qraw.IsProjectedSubinstance P)
    (hcycle : P.IsCycleConsistent) (hfragment : ¬ Qraw.IsFragmented)
    (root y : Qraw.vars) (hroot : Qraw.Occurs root.val) (hy : Qraw.Occurs y.val)
    (F : FinitePartition (P.domains root.val) t)
    (hlinked : ∀ i a, a ∈ F.blocks i → ∀ b,
      LinkedByPaths (Qraw.withDomains P.domains).codedInstance (Qraw.withDomains P.domains).codedDomains root a b →
        b ∈ F.blocks i) :
    y.val ∈ P.assignedVariables (propagatedPartitionState P hcycle.oneConsistent
      (Qraw.embeddedVariable P hproj root) F) := by
  obtain ⟨path⟩ := (Qraw.withDomains P.domains).exists_variable_path_of_not_fragmented hfragment root y hroot hy
  exact Finset.mem_filter.mpr ⟨hproj.1 y.property,
    propagated_known_along_projected_path P Qraw hproj hcycle root y F hlinked path⟩

end ImpDichotomy.CSP
