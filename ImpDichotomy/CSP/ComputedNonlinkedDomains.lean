import ImpDichotomy.CSP.ScopedValueComponents
import ImpDichotomy.CSP.ActiveDomainProfiles

/-!
# Computed original value-components and finite eligible-root search

The data use the actual bounded value-component program. At unused names
the active profile retains the original domain; pruning later removes
only declarations, while retaining every constraint, including nullaries.
-/

namespace ImpDichotomy.CSP.ScopedInstance

variable {D : Type} [Fintype D] [DecidableEq D] {n : ℕ}

def computedComponentDomains (P : ScopedInstance (Fin n) D) (root : Fin n) (a : D) : Fin n→Finset D :=
  ValueComponentPropagation.run P.valueEdges (n*Fintype.card D+1) (componentSeed root a)

theorem computedComponentDomains_eq_reachableSets (P : ScopedInstance (Fin n) D) (root : Fin n) (a : D) :
    P.computedComponentDomains root a=
      ValueComponentPropagation.reachableSets P.valueEdges (componentSeed root a) :=
  ValueComponentPropagation.run_eq_reachableSets _ _ _ (by simp only [Fintype.card_fin]; omega)

theorem mem_computedComponentDomains (P : ScopedInstance (Fin n) D) (root y : Fin n) (a b : D) :
    b∈P.computedComponentDomains root a y ↔ P.ValueConnected (root,a) (y,b) :=
  P.mem_computedValueComponent root y a b

omit [Fintype D] in
theorem valueConnected_endpoint_mem (P : ScopedInstance (Fin n) D)
    {x y : Fin n} {a b : D} (ha : a∈P.domains x)
    (h : P.ValueConnected (x,a) (y,b)) : b∈P.domains y := by
  have lift {u v : Fin n×D} (h : P.ValueConnected u v) (hu : u.2∈P.domains u.1) :
      v.2∈P.domains v.1 := by
    induction h with
    | refl => exact hu
    | @tail v z path edge ih =>
      obtain ⟨c,hc,i,j,_,hj,hpair⟩ := edge
      have hmem := (c.binaryProjection_contained P.domains i j _ hpair).2
      rwa [hj] at hmem
  exact lift h ha

theorem computedComponentDomains_subset (P : ScopedInstance (Fin n) D) (root : Fin n)
    {a : D} (ha : a∈P.domains root) (y : Fin n) :
    P.computedComponentDomains root a y⊆P.domains y := by
  intro b hb
  exact P.valueConnected_endpoint_mem ha ((P.mem_computedComponentDomains root y a b).mp hb)

def computedActiveDomains (P : ScopedInstance (Fin n) D) (root : Fin n) (a : D) : Fin n→Finset D :=
  fun y => if y∈P.activeVariables then P.computedComponentDomains root a y else P.domains y

theorem computedActiveDomains_of_occurs (P : ScopedInstance (Fin n) D) (root y : Fin n) (a : D)
    (hy : P.Occurs y) : P.computedActiveDomains root a y=P.computedComponentDomains root a y := by
  simp only [computedActiveDomains,if_pos ((P.mem_activeVariables y).mpr hy)]

theorem computedActiveDomains_of_not_occurs (P : ScopedInstance (Fin n) D) (root y : Fin n) (a : D)
    (hy : ¬P.Occurs y) : P.computedActiveDomains root a y=P.domains y := by
  simp only [computedActiveDomains,if_neg (fun h => hy ((P.mem_activeVariables y).mp h))]

theorem computedActiveDomains_subset (P : ScopedInstance (Fin n) D) (root : Fin n)
    {a : D} (ha : a∈P.domains root) (y : Fin n) :
    P.computedActiveDomains root a y⊆P.domains y := by
  unfold computedActiveDomains
  split_ifs
  · exact P.computedComponentDomains_subset root ha y
  · exact Finset.Subset.refl _

def computedNonlinkedInput (P : ScopedInstance (Fin n) D) (root : Fin n) (a : D) : ScopedInstance (Fin n) D :=
  P.pruneUnused.withDomains (P.computedActiveDomains root a)

def computedPinnedInput (P : ScopedInstance (Fin n) D) (G : Fin n→Finset D)
    (root : Fin n) (a : D) : ScopedInstance (Fin n) D :=
  P.pruneUnused.withDomains (fun y => P.computedActiveDomains root a y∩G y)

def rawComputedNonlinkedInput (P : ScopedInstance (Fin n) D) (root : Fin n) (a : D) : ScopedInstance (Fin n) D :=
  P.pruneUnused.withDomains (P.computedComponentDomains root a)

def rawComputedPinnedInput (P : ScopedInstance (Fin n) D) (G : Fin n→Finset D)
    (root : Fin n) (a : D) : ScopedInstance (Fin n) D :=
  P.pruneUnused.withDomains (fun y => P.computedComponentDomains root a y∩G y)

theorem computedComponentDomains_empty_of_not_occurs (P : ScopedInstance (Fin n) D)
    (root y : Fin n) (a : D) (hroot : P.Occurs root) (hy : ¬P.Occurs y) :
    P.computedComponentDomains root a y=∅ := by
  have lift {u v : Fin n×D} (h : P.ValueConnected u v) (hu : P.Occurs u.1) : P.Occurs v.1 := by
    induction h with
    | refl => exact hu
    | @tail v z path edge ih =>
      obtain ⟨c,hc,i,j,_,hj,_⟩ := edge
      exact ⟨c,hc,hj ▸ j.property⟩
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro b hb
  exact hy (lift ((P.mem_computedComponentDomains root y a b).mp hb) hroot)

theorem rawComputedPinnedInput_solutions_eq (P : ScopedInstance (Fin n) D)
    (G : Fin n→Finset D) (root : Fin n) (a : D) :
    (P.rawComputedPinnedInput G root a).Solutions=(P.computedPinnedInput G root a).Solutions := by
  ext row
  constructor
  · intro h
    refine ⟨?_,h.2⟩
    intro x
    have hx := h.1 x
    change row x∈P.computedComponentDomains root a x.val∩G x.val at hx
    change row x∈P.computedActiveDomains root a x.val∩G x.val
    have hactive : x.val∈P.activeVariables := x.property
    simpa only [computedActiveDomains,if_pos hactive] using hx
  · intro h
    refine ⟨?_,h.2⟩
    intro x
    have hx := h.1 x
    change row x∈P.computedActiveDomains root a x.val∩G x.val at hx
    change row x∈P.computedComponentDomains root a x.val∩G x.val
    have hactive : x.val∈P.activeVariables := x.property
    simpa only [computedActiveDomains,if_pos hactive] using hx

def eligibleComponentRoot (P : ScopedInstance (Fin n) D) (alphabet : List D) (root : Fin n) : Bool :=
  decide (root∈P.activeVariables) && alphabet.any (fun a => decide (a∈P.domains root) &&
    alphabet.any (fun b => decide (b∈P.domains root) && decide (b∉P.computedComponentDomains root a root)))

theorem eligibleComponentRoot_iff (P : ScopedInstance (Fin n) D) (alphabet : List D)
    (complete : ∀ a,a∈alphabet) (root : Fin n) :
    P.eligibleComponentRoot alphabet root=true ↔
      P.Occurs root ∧ ∃ a∈P.domains root,∃ b∈P.domains root,
        ¬P.ValueConnected (root,a) (root,b) := by
  simp only [eligibleComponentRoot,Bool.and_eq_true,decide_eq_true_eq,List.any_eq_true]
  rw [P.mem_activeVariables root]
  constructor
  · rintro ⟨hocc,a,_,ha,b,_,hb,hnot⟩
    exact ⟨hocc,a,ha,b,hb,fun h => hnot ((P.mem_computedComponentDomains root root a b).mpr h)⟩
  · rintro ⟨hocc,a,ha,b,hb,hnot⟩
    exact ⟨hocc,a,complete a,ha,b,complete b,hb,
      fun h => hnot ((P.mem_computedComponentDomains root root a b).mp h)⟩

def firstEligibleComponentRoot (P : ScopedInstance (Fin n) D) (alphabet : List D) : Option (Fin n) :=
  (List.ofFn (fun x : Fin n => x)).find? (P.eligibleComponentRoot alphabet)

theorem firstEligibleComponentRoot_some (P : ScopedInstance (Fin n) D) (alphabet : List D)
    (complete : ∀ a,a∈alphabet) {root : Fin n}
    (h : P.firstEligibleComponentRoot alphabet=some root) :
    P.Occurs root ∧ ∃ a∈P.domains root,∃ b∈P.domains root,
      ¬P.ValueConnected (root,a) (root,b) :=
  (P.eligibleComponentRoot_iff alphabet complete root).mp (List.find?_some h)

theorem firstEligibleComponentRoot_none_iff (P : ScopedInstance (Fin n) D) (alphabet : List D)
    (complete : ∀ a,a∈alphabet) : P.firstEligibleComponentRoot alphabet=none ↔ P.IsLinked := by
  rw [firstEligibleComponentRoot,List.find?_eq_none]
  constructor
  · intro h x hx a ha b hb
    by_contra hnot
    exact h x (List.mem_ofFn.mpr ⟨x,rfl⟩)
      ((P.eligibleComponentRoot_iff alphabet complete x).mpr ⟨hx,a,ha,b,hb,hnot⟩)
  · intro h x _ htrue
    obtain ⟨hx,a,ha,b,hb,hnot⟩ := (P.eligibleComponentRoot_iff alphabet complete x).mp htrue
    exact hnot (h x hx a ha b hb)

theorem exists_firstEligibleComponentRoot (P : ScopedInstance (Fin n) D) (alphabet : List D)
    (complete : ∀ a,a∈alphabet) (hnl : ¬P.IsLinked) :
    ∃ root,P.firstEligibleComponentRoot alphabet=some root := by
  cases h : P.firstEligibleComponentRoot alphabet with
  | none => exact False.elim (hnl ((P.firstEligibleComponentRoot_none_iff alphabet complete).mp h))
  | some root => exact ⟨root,rfl⟩

end ImpDichotomy.CSP.ScopedInstance
