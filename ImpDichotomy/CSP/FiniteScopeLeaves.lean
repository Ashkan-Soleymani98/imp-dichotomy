import ImpDichotomy.CSP.BinaryScopeForests

/-!
# Finite forest leaves are actual singly occurring constraint variables

Unused isolated variables do not cause a spurious leaf: start in the
component of an actual edge.  Degree one is transported back from that
finite tree, and the actual avoiding-path contradiction excludes parallel
constraint edges.  Thus the resulting variable occurs in exactly one
constraint of the actual selected component.
-/

namespace SimpleGraph

variable {V : Type} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]

theorem IsAcyclic.exists_degree_one_of_adj (hG : G.IsAcyclic) {u v : V} (huv : G.Adj u v) :
    ∃ x : V, G.degree x = 1 := by
  classical
  let C := G.connectedComponentMk u
  let uC : C := ⟨u, rfl⟩
  let vC : C := ⟨v, C.mem_supp_of_adj_mem_supp uC.property huv⟩
  have hne : uC ≠ vC := fun h => huv.ne (congrArg Subtype.val h)
  letI : Nontrivial C := ⟨⟨uC, vC, hne⟩⟩
  letI : Fintype C := Fintype.ofFinite C
  obtain ⟨x, hx⟩ := (hG.isTree_connectedComponent C).exists_vert_degree_one_of_nontrivial
  let e : C.toSimpleGraph.neighborSet x ≃ G.neighborSet x.val := {
    toFun := fun y => ⟨y.val.val, y.property⟩
    invFun := fun y => ⟨⟨y.val, C.mem_supp_of_adj_mem_supp x.property y.property⟩, y.property⟩
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl
  }
  have hdeg : C.toSimpleGraph.degree x = G.degree x.val := by
    simpa only [card_neighborSet_eq_degree] using Fintype.card_congr e
  exact ⟨x.val, hdeg.symm.trans hx⟩

end SimpleGraph

namespace ImpDichotomy.CSP.Heterogeneous.ForkData

open Algebra Relations

variable {X : Type} {A : X → Type} {m k : ℕ} [Fintype X]
  {P : System X A m} [∀ j, DecidableEq (P.constraint j).Index]
  {w : ∀ x, (Fin k → A x) → A x} (F : ForkData P w) [∀ x, Finite (A x)]

theorem component_exists_single_constraint_variable (root : Fin m)
    (hcycle : P.IsPathCycleConsistent) (hinj : ∀ j, Function.Injective (P.constraint j).scope)
    (hlinked : ∀ j : Fin (F.componentList root).length,
      ∀ i : ((F.componentSystem root).constraint j).Index,
        (F.componentSystem root).LinkedPairs (((F.componentSystem root).constraint j).scope i)
            (((F.componentSystem root).constraint j).scope i) =
          coordinateFork ((F.componentSystem root).constraint j).relation i)
    {domains : ∀ x, Set (A x)} (hcr : P.IsCrucial w domains)
    (r₀ : Fin (F.componentList root).length) (i₀ : ((F.componentSystem root).constraint r₀).Index) :
    ∃ x : X, ∃ r : Fin (F.componentList root).length,
      x ∈ ((F.componentSystem root).constraint r).scopeVariables ∧
      ∀ s : Fin (F.componentList root).length,
        x ∈ ((F.componentSystem root).constraint s).scopeVariables → s = r := by
  classical
  let Q := F.componentSystem root
  let G := F.componentForkData root
  have hQinj : ∀ j, Function.Injective (Q.constraint j).scope :=
    fun j => hinj ((F.componentList root).get j)
  obtain ⟨j₀, hj₀⟩ := G.exists_other_argument r₀ i₀
  have hne : (Q.constraint r₀).scope i₀ ≠ (Q.constraint r₀).scope j₀ :=
    fun h => hj₀ (hQinj r₀ h).symm
  have hedge : Q.scopeGraph.Adj ((Q.constraint r₀).scope i₀) ((Q.constraint r₀).scope j₀) :=
    ⟨hne, r₀, i₀, j₀, rfl, rfl⟩
  have hforest := F.component_scopeGraph_acyclic root hcycle hinj hlinked hcr
  obtain ⟨x, hx⟩ := hforest.exists_degree_one_of_adj Q.scopeGraph hedge
  obtain ⟨y, hy⟩ := Finset.card_eq_one.mp hx
  have hxy : Q.scopeGraph.Adj x y := by
    apply (Q.scopeGraph.mem_neighborFinset x y).mp
    rw [hy]
    exact Finset.mem_singleton_self y
  have honly : ∀ z, Q.scopeGraph.Adj x z → z = y := by
    intro z hz
    have hz' := (Q.scopeGraph.mem_neighborFinset x z).mpr hz
    rw [hy] at hz'
    exact Finset.mem_singleton.mp hz'
  have hne_xy := hxy.1
  obtain ⟨_, r, i, j, hi, hj⟩ := hxy
  refine ⟨x, r, ⟨i, hi⟩, ?_⟩
  intro s hs
  by_contra hsr
  obtain ⟨p, hp⟩ := hs
  obtain ⟨q, hqp⟩ := G.exists_other_argument s p
  have hxq : x ≠ (Q.constraint s).scope q := by
    intro h
    exact hqp (hQinj s (h.symm.trans hp.symm))
  have hq : (Q.constraint s).scope q = y :=
    honly _ ⟨hxq, s, p, q, hp, rfl⟩
  let path : ConstraintPath Q ((Q.constraint r).scope i) ((Q.constraint r).scope j) :=
    (ConstraintPath.transport (hi.trans hp.symm)).append
      ((ConstraintPath.step s p q).append (ConstraintPath.transport (hq.trans hj.symm)))
  have havoid : path.Avoids r := ⟨True.intro, hsr, True.intro⟩
  have hij : i ≠ j := fun h => hne_xy (hi.symm.trans ((congrArg (Q.constraint r).scope h).trans hj))
  exact F.component_no_avoiding_binary_path root hcycle hinj hlinked hcr r hij path havoid

end ImpDichotomy.CSP.Heterogeneous.ForkData
