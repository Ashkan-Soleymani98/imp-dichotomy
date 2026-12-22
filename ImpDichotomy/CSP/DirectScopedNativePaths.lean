import ImpDichotomy.CSP.NumberedCoverIrreducibility
import ImpDichotomy.CSP.NativeScopedCanonicalSystems

/-! # Native/scoped cover and value-path lemmas on arbitrary finite names -/

namespace ImpDichotomy.CSP.Heterogeneous

open Algebra AlgebraicReductions

variable {X D : Type} [Fintype X] [DecidableEq X] [Fintype D] [DecidableEq D]
    {r m : ℕ} {w : (Fin r → D) → D}

theorem System.direct_toScoped_domainSystem_cover
    (A : ScopedInstance.ClosedDomains (X := X) w)
    (P : System X (fun x => (A.domains x : Set D)) m) :
    ExpandedCovering P (fun x : P.toScoped.vars => x.val) (P.toScoped.domainSystem A) := by
  constructor
  intro j
  let source := P.scopedIndexEquiv.symm j
  let c := P.toScoped.constraints.get j
  have hget : c=(P.constraint source).toScoped := by
    simpa [source,c] using P.get_scopedIndex source
  refine Or.inl ⟨?_,source,?_,?_⟩
  · intro i i' h
    exact Subtype.ext h
  · rintro x ⟨i,rfl⟩
    have hi : i.val∈(P.constraint source).physicalScope := by
      change i.val∈(P.constraint source).toScoped.scope
      rw [← hget]
      exact i.property
    obtain ⟨q,_,hq⟩ := Finset.mem_image.mp hi
    exact ⟨q,hq⟩
  · intro a ha
    let φ : P.toScoped.vars → D := fun x => (a x.val).val
    have hnative : φ∈(P.constraint source).toScoped.predicateOn P.toScoped.vars
        (Finset.subset_univ _) :=
      ((P.constraint source).toScoped_satisfies_assignment_iff a).mpr ha
    have heq := ScopedConstraint.predicateOn_congr hget P.toScoped.vars
      (Finset.subset_univ _) (Finset.subset_univ _)
    change φ∈c.predicateOn P.toScoped.vars (Finset.subset_univ _)
    exact (Eq.to_iff (congrArg (fun R => φ∈R) heq)).mpr hnative

end ImpDichotomy.CSP.Heterogeneous

namespace ImpDichotomy.CSP.ScopedInstance

open Algebra AlgebraicReductions Heterogeneous

variable {X D : Type} [DecidableEq X] [DecidableEq D]
    {r : ℕ} {w : (Fin r → D) → D}

theorem direct_withDomains_valueStep_iff (P : ScopedInstance X D) (domains : Domains X D)
    (hdom : ∀ x∈P.vars,domains x=P.domains x) (u v : X × D) :
    (P.withDomains domains).ValueStep u v ↔ P.ValueStep u v := by
  constructor
  · rintro ⟨c,hc,x,y,hx,hy,hab⟩
    refine ⟨c,hc,x,y,hx,hy,?_⟩
    change (u.2,v.2)∈c.binaryProjection domains x y at hab
    rwa [c.binaryProjection_domains_congr (fun q => hdom q.val (P.scopes_subset c hc q.property)) x y] at hab
  · rintro ⟨c,hc,x,y,hx,hy,hab⟩
    refine ⟨c,hc,x,y,hx,hy,?_⟩
    change (u.2,v.2)∈c.binaryProjection domains x y
    rwa [c.binaryProjection_domains_congr (fun q => hdom q.val (P.scopes_subset c hc q.property)) x y]

theorem direct_withDomains_valueConnected_iff (P : ScopedInstance X D) (domains : Domains X D)
    (hdom : ∀ x∈P.vars,domains x=P.domains x) (u v : X × D) :
    (P.withDomains domains).ValueConnected u v ↔ P.ValueConnected u v := by
  constructor
  · intro h
    induction h with
    | refl => exact .refl
    | tail huv hvw ih => exact ih.tail ((P.direct_withDomains_valueStep_iff domains hdom _ _).mp hvw)
  · intro h
    induction h with
    | refl => exact .refl
    | tail huv hvw ih => exact ih.tail ((P.direct_withDomains_valueStep_iff domains hdom _ _).mpr hvw)

theorem direct_nativePath_valueConnected (P : ScopedInstance X D)
    (A : ClosedDomains (X := X) w) {x y : P.vars}
    (path : Heterogeneous.ConstraintPath (P.domainSystem A) x y)
    (a : (A.domains x.val : Set D)) (b : (A.domains y.val : Set D))
    (h : path.Supports a b) :
    (P.withDomains A.domains).ValueConnected (x.val,a.val) (y.val,b.val) := by
  induction path with
  | nil =>
      have hab := congrArg Subtype.val h
      rw [hab]
      exact .refl
  | transport e =>
      cases e
      change a=b at h
      have hab := congrArg Subtype.val h
      rw [hab]
      exact .refl
  | step j i i' =>
      obtain ⟨t,ht,_,hti,hti'⟩ := h
      apply Relation.ReflTransGen.single
      refine ⟨P.constraints.get j,List.get_mem _ j,i,i',rfl,rfl,?_⟩
      apply (ScopedConstraint.mem_binaryProjection _ A.domains i i' a.val b.val).mpr
      exact ⟨fun q => (t q).val,ht,fun q => (t q).property,
        congrArg Subtype.val hti,congrArg Subtype.val hti'⟩
  | append p q ihp ihq =>
      obtain ⟨c,hac,hcb⟩ := h
      exact (ihp a c hac).trans (ihq c b hcb)

theorem direct_native_linkedPairs_valueConnected (P : ScopedInstance X D)
    (A : ClosedDomains (X := X) w) {x y : P.vars}
    {a : (A.domains x.val : Set D)} {b : (A.domains y.val : Set D)}
    (h : (a,b)∈(P.domainSystem A).LinkedPairs x y) :
    (P.withDomains A.domains).ValueConnected (x.val,a.val) (y.val,b.val) := by
  obtain ⟨path,hp⟩ := h
  exact P.direct_nativePath_valueConnected A path a b hp

theorem direct_linked_of_one_occurring_universal
    (U : ScopedInstance X D) (A : ClosedDomains (X := X) w)
    (hdom : ∀ z∈U.vars,A.domains z=U.domains z)
    (hnf : ¬U.IsFragmented) (hcycle : (U.domainSystem A).IsPathCycleConsistent)
    (x : U.vars) (hx : U.Occurs x.val)
    (hloop : ∀ a∈U.domains x.val,∀ b∈U.domains x.val,
      U.ValueConnected (x.val,a) (x.val,b)) : U.IsLinked := by
  intro y hy a ha b hb
  have hyVars : y∈U.vars := by obtain ⟨c,hc,hyc⟩ := hy; exact U.scopes_subset c hc hyc
  let y' : U.vars := ⟨y,hyVars⟩
  obtain ⟨path⟩ := U.native_path_of_not_fragmented A hnf (x := y') (y := x) hy hx
  let a' : (A.domains y : Set D) := ⟨a,(hdom y hyVars).symm ▸ ha⟩
  let b' : (A.domains y : Set D) := ⟨b,(hdom y hyVars).symm ▸ hb⟩
  obtain ⟨c,hac,_⟩ := hcycle y' a' (path.append path.reverse)
  obtain ⟨d,hbd,_⟩ := hcycle y' b' (path.append path.reverse)
  have hac' := (U.direct_withDomains_valueConnected_iff A.domains hdom _ _).mp
    (U.direct_native_linkedPairs_valueConnected A (a := a') (b := c) ⟨path,hac⟩)
  have hbd' := (U.direct_withDomains_valueConnected_iff A.domains hdom _ _).mp
    (U.direct_native_linkedPairs_valueConnected A (a := b') (b := d) ⟨path,hbd⟩)
  exact hac'.trans ((hloop c.val ((hdom x.val x.property) ▸ c.property)
    d.val ((hdom x.val x.property) ▸ d.property)).trans (U.valueConnected_symm hbd'))

end ImpDichotomy.CSP.ScopedInstance
