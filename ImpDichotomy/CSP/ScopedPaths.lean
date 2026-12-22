import ImpDichotomy.CSP.Irreducibility

/-!
# Exact agreement between scoped value connectivity and constraint paths

The distinct-variable representation preserves the endpoint relation of each
actual original constraint, including repeated positions. Its value-component
notion therefore agrees exactly with the existing `ConstraintPath` semantics.
-/

namespace ImpDichotomy.CSP

variable {X D : Type} [DecidableEq X] [DecidableEq D] [Fintype X] [Fintype D]
  {Γ : Language D}

theorem scopedInstanceOf_valueStep_iff (P : Instance Γ X) (domains : Domains X D)
    (x y : X) (a b : D) :
    (scopedInstanceOf P domains).ValueStep (x, a) (y, b) ↔
      ∃ link : ConstraintLink P x y, link.Supports domains a b := by
  classical
  constructor
  · rintro ⟨c', hc', u, v, hux, hvy, huv⟩
    obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hc'
    obtain ⟨i, hi, hicu⟩ := Finset.mem_image.mp u.property
    obtain ⟨j, hj, hjcv⟩ := Finset.mem_image.mp v.property
    let link : ConstraintLink P x y := ⟨c, hc, i, j, hicu.trans hux, hjcv.trans hvy⟩
    obtain ⟨z, hz, hadm, hzu, hzv⟩ :=
      (ScopedConstraint.mem_binaryProjection _ domains u v a b).mp huv
    refine ⟨link, (fun r => z ⟨c.scope r, Finset.mem_image.mpr ⟨r, by simp, rfl⟩⟩),
      (Finset.mem_filter.mp hz).2, ?_, ?_, ?_⟩
    · constructor
      · intro r
        exact hadm _
      · intro r s hrs
        exact congrArg z (Subtype.ext hrs)
    · exact (congrArg z (Subtype.ext hicu)).trans hzu
    · exact (congrArg z (Subtype.ext hjcv)).trans hzv
  · rintro ⟨link, z, hz, hadm, hfirst, hlast⟩
    let c := link.constraint
    have hpos (x : originalScope c) : ∃ i, c.scope i = x.val := by
      obtain ⟨i, hi, hix⟩ := Finset.mem_image.mp x.property
      exact ⟨i, hix⟩
    choose pos hpos using hpos
    let u : originalScope c → D := fun x => z (pos x)
    have hu (i : Fin (Γ.arity c.symbol)) :
        u ⟨c.scope i, Finset.mem_image.mpr ⟨i, by simp, rfl⟩⟩ = z i := by
      exact hadm.2 _ i (hpos _)
    have htable : u ∈ (scopedConstraintOf c).table := by
      apply Finset.mem_filter.mpr
      refine ⟨Finset.mem_univ _, ?_⟩
      simpa only [hu] using hz
    have huadm : (scopedConstraintOf c).Admissible domains u := by
      intro q
      have h := hadm.1 (pos q)
      change z (pos q) ∈ domains (c.scope (pos q)) at h
      rw [hpos q] at h
      exact h
    let cx : (scopedConstraintOf c).scope :=
      ⟨x, Finset.mem_image.mpr ⟨link.first, by simp, link.first_scope⟩⟩
    let cy : (scopedConstraintOf c).scope :=
      ⟨y, Finset.mem_image.mpr ⟨link.last, by simp, link.last_scope⟩⟩
    refine ⟨scopedConstraintOf c, List.mem_map.mpr ⟨c, link.member, rfl⟩,
      cx, cy, rfl, rfl, ?_⟩
    apply (ScopedConstraint.mem_binaryProjection _ domains cx cy a b).mpr
    refine ⟨u, htable, huadm, ?_, ?_⟩
    · have hx : (⟨c.scope link.first, Finset.mem_image.mpr ⟨link.first, by simp, rfl⟩⟩ : originalScope c) = cx :=
        Subtype.ext link.first_scope
      rw [← hx]
      exact (hu link.first).trans hfirst
    · have hy : (⟨c.scope link.last, Finset.mem_image.mpr ⟨link.last, by simp, rfl⟩⟩ : originalScope c) = cy :=
        Subtype.ext link.last_scope
      rw [← hy]
      exact (hu link.last).trans hlast

theorem scopedInstanceOf_valueConnected_iff (P : Instance Γ X) (domains : Domains X D)
    (x y : X) (a b : D) (ha : a ∈ domains x) :
    (scopedInstanceOf P domains).ValueConnected (x, a) (y, b) ↔
      ∃ path : ConstraintPath P x y, path.Supports domains a b := by
  constructor
  · intro h
    have build {u v : X × D}
        (h : (scopedInstanceOf P domains).ValueConnected u v) (hu : u.2 ∈ domains u.1) :
        ∃ path : ConstraintPath P u.1 v.1, path.Supports domains u.2 v.2 := by
      induction h with
      | refl => exact ⟨.nil _, rfl, hu⟩
      | @tail v w huv hvw ih =>
          obtain ⟨path, hpath⟩ := ih
          obtain ⟨link, hlink⟩ := (scopedInstanceOf_valueStep_iff P domains _ _ _ _).mp hvw
          exact ⟨path.append (.cons link (.nil _)),
            hpath.append ⟨_, hlink, rfl, hlink.endpoints.2⟩⟩
    exact build h ha
  · rintro ⟨path, hpath⟩
    induction path generalizing a with
    | nil x =>
        rcases hpath with ⟨rfl, _⟩
        exact .refl
    | cons link rest ih =>
        obtain ⟨c, hac, hcb⟩ := hpath
        exact (Relation.ReflTransGen.single
          ((scopedInstanceOf_valueStep_iff P domains _ _ _ _).mpr ⟨link, hac⟩)).trans
          (ih c hac.endpoints.2 hcb)

theorem scopedInstanceOf_linked_iff (P : Instance Γ X) (domains : Domains X D)
    (x : X) (a b : D) (ha : a ∈ domains x) :
    (scopedInstanceOf P domains).ValueConnected (x, a) (x, b) ↔
      LinkedByPaths P domains x a b :=
  scopedInstanceOf_valueConnected_iff P domains x x a b ha

end ImpDichotomy.CSP
