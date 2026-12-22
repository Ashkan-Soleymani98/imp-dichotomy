import ImpDichotomy.CSP.ComputedNonlinkedDomains
import ImpDichotomy.CSP.ScopedNativeSupports
import ImpDichotomy.CSP.FiniteLinkedComponentAlgebras

/-!
# Computed physical components are the actual native linked components

Every physical row is an actual row on the displayed current carriers.
The two path relations agree exactly; no path-lifting premise is assumed.
Unused variables retain their original domains only in the active profile.
-/

namespace ImpDichotomy.CSP.ScopedInstance

open Algebra Heterogeneous

variable {D : Type} [Fintype D] [DecidableEq D] {n r : ℕ} {w : (Fin r→D)→D}
    (P : ScopedInstance (Fin n) D) (B : ClosedDomains (X := Fin n) w)

theorem domainSystem_linkedPairs_of_valueStep {x y : P.vars}
    (a : (B.domains x.val : Set D)) (b : (B.domains y.val : Set D))
    (h : (P.withDomains B.domains).ValueStep (x.val,a.val) (y.val,b.val)) :
    (a,b)∈(P.domainSystem B).LinkedPairs x y := by
  obtain ⟨c,hc,i,i',hi,hi',hpair⟩ := h
  obtain ⟨j,hj⟩ := List.mem_iff_get.mp hc
  subst c
  obtain ⟨row,hrow,hadm,hri,hri'⟩ :=
    (ScopedConstraint.mem_binaryProjection _ B.domains i i' a.val b.val).mp hpair
  let t : ∀ q : ((P.domainSystem B).constraint j).Index,
      (B.domains (((P.domainSystem B).constraint j).scope q).val : Set D) :=
    fun q => ⟨row q,hadm q⟩
  have ei : ((P.domainSystem B).constraint j).scope i=x := Subtype.ext hi
  have ei' : ((P.domainSystem B).constraint j).scope i'=y := Subtype.ext hi'
  refine ⟨(Heterogeneous.ConstraintPath.transport (P := P.domainSystem B) ei.symm).append
    ((Heterogeneous.ConstraintPath.step (P := P.domainSystem B) j i i').append
      (Heterogeneous.ConstraintPath.transport (P := P.domainSystem B) ei')),t i,?_,t i',?_,?_⟩
  · apply Subtype.ext
    exact (Heterogeneous.castValue_subtype_val
      (A := fun x : P.vars => B.domains x.val) ei.symm a).trans hri.symm
  · exact ⟨t,hrow,((P.domainSystem B).constraint j).coherentTuple_of_scope_injective
      (P.domainSystem_scope_injective B j) t,rfl,rfl⟩
  · apply Subtype.ext
    exact (Heterogeneous.castValue_subtype_val
      (A := fun x : P.vars => B.domains x.val) ei' (t i')).trans hri'

theorem domainSystem_linkedPairs_of_valueConnected {x y : P.vars}
    (a : (B.domains x.val : Set D)) (b : (B.domains y.val : Set D))
    (h : (P.withDomains B.domains).ValueConnected (x.val,a.val) (y.val,b.val)) :
    (a,b)∈(P.domainSystem B).LinkedPairs x y := by
  have lift {u v : Fin n×D} (h : (P.withDomains B.domains).ValueConnected u v)
      (hu : u.1∈P.vars) (hau : u.2∈B.domains u.1) :
      ∃ hv : v.1∈P.vars,∃ hav : v.2∈B.domains v.1,
        (⟨u.2,hau⟩,⟨v.2,hav⟩)∈(P.domainSystem B).LinkedPairs ⟨u.1,hu⟩ ⟨v.1,hv⟩ := by
    induction h with
    | refl => exact ⟨hu,hau,(P.domainSystem B).linkedPairs_refl _ _⟩
    | @tail v z path edge ih =>
      obtain ⟨hv,hav,hpath⟩ := ih
      have hz : z.1∈P.vars := ((P.withDomains B.domains).valueStep_endpoints edge).2
      have haz : z.2∈B.domains z.1 := by
        obtain ⟨c,hc,i,j,_,hj,hpair⟩ := edge
        have hm := (c.binaryProjection_contained B.domains i j _ hpair).2
        rwa [hj] at hm
      exact ⟨hz,haz,(P.domainSystem B).linkedPairs_trans hpath
        (P.domainSystem_linkedPairs_of_valueStep B (x := ⟨v.1,hv⟩) (y := ⟨z.1,hz⟩)
          ⟨v.2,hav⟩ ⟨z.2,haz⟩ edge)⟩
  obtain ⟨hy,hb,hlinked⟩ := lift h x.property a.property
  simpa only [Subtype.eta] using hlinked

theorem domainSystem_linkedPairs_iff_valueConnected {x y : P.vars}
    (a : (B.domains x.val : Set D)) (b : (B.domains y.val : Set D)) :
    (a,b)∈(P.domainSystem B).LinkedPairs x y ↔
      (P.withDomains B.domains).ValueConnected (x.val,a.val) (y.val,b.val) :=
  ⟨P.native_linkedPairs_valueConnected B,P.domainSystem_linkedPairs_of_valueConnected B a b⟩

omit [Fintype D] [DecidableEq D] in
theorem domainSystem_occurs_iff (x : P.vars) :
    (P.domainSystem B).Occurs x ↔ P.Occurs x.val := by
  constructor
  · rintro ⟨⟨j,i⟩,hi⟩
    exact ⟨P.constraints.get j,List.get_mem _ j,(congrArg Subtype.val hi) ▸ i.property⟩
  · rintro ⟨c,hc,hx⟩
    obtain ⟨j,rfl⟩ := List.mem_iff_get.mp hc
    exact ⟨⟨j,⟨x.val,hx⟩⟩,Subtype.ext rfl⟩

theorem computedActiveDomains_eq_native (hdom : B.domains=P.domains)
    (root : P.vars) (a : (B.domains root.val : Set D)) (y : P.vars) :
    P.computedActiveDomains root.val a.val y.val=
      (P.domainSystem B).activeLinkedFiniteDomains root a y := by
  classical
  have hconn : (P.withDomains B.domains).ValueConnected=
      P.ValueConnected := by rw [hdom]; rfl
  ext b
  by_cases hy : P.Occurs y.val
  · rw [P.computedActiveDomains_of_occurs root.val y.val a.val hy]
    constructor
    · intro hb
      have hbdom := P.computedComponentDomains_subset root.val (hdom ▸ a.property) y.val hb
      let b' : (B.domains y.val : Set D) := ⟨b,hdom.symm ▸ hbdom⟩
      apply ((P.domainSystem B).mem_activeLinkedFiniteDomains_iff root a y b').mpr
      rw [(P.domainSystem B).activeLinkedDomain_of_occurs root a ((P.domainSystem_occurs_iff B y).mpr hy)]
      apply P.domainSystem_linkedPairs_of_valueConnected B a b'
      rw [hconn]
      exact (P.mem_computedComponentDomains root.val y.val a.val b).mp hb
    · intro hb
      let b' : (B.domains y.val : Set D) :=
        ⟨b,(P.domainSystem B).activeLinkedFiniteDomains_subset root a y hb⟩
      have hnative := ((P.domainSystem B).mem_activeLinkedFiniteDomains_iff root a y b').mp hb
      rw [(P.domainSystem B).activeLinkedDomain_of_occurs root a ((P.domainSystem_occurs_iff B y).mpr hy)] at hnative
      apply (P.mem_computedComponentDomains root.val y.val a.val b).mpr
      rw [←hconn]
      exact (P.domainSystem_linkedPairs_iff_valueConnected B a b').mp hnative
  · rw [P.computedActiveDomains_of_not_occurs root.val y.val a.val hy]
    constructor
    · intro hb
      let b' : (B.domains y.val : Set D) := ⟨b,hdom.symm ▸ hb⟩
      apply ((P.domainSystem B).mem_activeLinkedFiniteDomains_iff root a y b').mpr
      simp only [System.activeLinkedDomain,if_neg (fun h => hy ((P.domainSystem_occurs_iff B y).mp h)),Set.mem_univ]
    · intro hb
      exact hdom ▸ (P.domainSystem B).activeLinkedFiniteDomains_subset root a y hb

end ImpDichotomy.CSP.ScopedInstance
