import ImpDichotomy.CSP.FiniteScopeLeaves
import ImpDichotomy.CSP.BinaryReducedRepairs
import ImpDichotomy.CSP.SplitAssignments

/-!
# The reduced binary leaf contradiction in Zhuk 9.13

Cruciality supplies a solution of the actual strict coordinate-extension
weakening.  One-consistency repairs its existential value inside the
reduced domain.  The leaf is the only component constraint affected by
that update; every outside congruence contains its chosen stable cover.
Thus the updated actual assignment solves the original restricted system.
-/

namespace ImpDichotomy.CSP.Heterogeneous.ForkData

open Algebra Relations

variable {X : Type} {A : X → Type} {m k : ℕ} [DecidableEq X]
  {P : System X A m} [∀ j, DecidableEq (P.constraint j).Index]
  {w : ∀ x, (Fin k → A x) → A x} (F : ForkData P w) [∀ x, Finite (A x)]

theorem crucial_binary_component_leaf_impossible [Fintype X]
    (root : Fin m) (hk : 0 < k)
    (hcycle : P.IsPathCycleConsistent) (hinj : ∀ j, Function.Injective (P.constraint j).scope)
    (hlinked : ∀ j : Fin (F.componentList root).length,
      ∀ i : ((F.componentSystem root).constraint j).Index,
        (F.componentSystem root).LinkedPairs (((F.componentSystem root).constraint j).scope i)
            (((F.componentSystem root).constraint j).scope i) =
          coordinateFork ((F.componentSystem root).constraint j).relation i)
    (selected : Fin (F.componentList root).length)
    (i : ((F.componentSystem root).constraint selected).Index)
    (hleaf : ∀ r : Fin (F.componentList root).length,
      ((F.componentSystem root).constraint selected).scope i ∈
        ((F.componentSystem root).constraint r).scopeVariables → r = selected)
    (hmin : ((F.componentSystem root).constraint selected).scope i ∈ F.componentMinVariables root)
    (hadj : ∀ c ∈ F.firstCharacteristic (((F.componentSystem root).constraint selected).scope i),
      ∀ d ∈ F.firstCharacteristic (((F.componentSystem root).constraint selected).scope i), AreAdjacent c d)
    {domains : ∀ x, Set (A x)} (hone : P.IsOneConsistentOn domains)
    (hc : P.IsCrucialConstraint w domains ((F.componentList root).get selected)) : False := by
  classical
  let r₀ := (F.componentList root).get selected
  let x := (P.constraint r₀).scope i
  let p : OccurrenceAt P x := OccurrenceAt.argument P r₀ i
  have hp : p.val.constraint ∈ F.componentConstraints root :=
    (F.mem_componentList root _).mp (List.get_mem _ _)
  obtain ⟨qmin, hqmin, hminimal⟩ := (F.mem_componentMinVariables root x).mp hmin
  have heqmin : F.congruenceAt p = F.congruenceAt qmin :=
    (F.component_congruenceAt_eq_linked root hk hcycle hlinked p hp).trans
      (F.component_congruenceAt_eq_linked root hk hcycle hlinked qmin hqmin).symm
  have hpmin : F.congruenceAt p ∈ F.firstCharacteristic x := heqmin.symm ▸ hminimal
  obtain ⟨j, hji⟩ := (F.componentForkData root).exists_other_argument selected i
  have hij := hji.symm
  have hcover := (F.componentForkData root).binary_arguments_of_linked_forks
    (fun r => hinj ((F.componentList root).get r)) hlinked selected i j hij
  let δ := chosenStableCover (F.irreducibleAt p)
  have hstrict : (P.constraint r₀).relation ⊂ coordinateExtension (P.constraint r₀).relation i δ :=
    coordinateExtension_strict (F.subdirect r₀) i (chosenStableCover_strict (F.irreducibleAt p))
  have hclosed : IsSubuniverse (Relations.productOperation (fun q => w ((P.constraint r₀).scope q)))
      (coordinateExtension (P.constraint r₀).relation i δ) :=
    coordinateExtension_closed _ (F.critical r₀).meet_irreducible.closed i
      (chosenStableCover_compatible (F.irreducibleAt p))
  obtain ⟨a, ha, hdomains⟩ := hc.weakened_solution
  letI : ∀ y, Nonempty (A y) := fun y => ⟨a y⟩
  have hext : (fun q => a ((P.constraint r₀).scope q)) ∈
      coordinateExtension (P.constraint r₀).relation i δ :=
    ha.2 ((P.constraint r₀).withRelation (coordinateExtension (P.constraint r₀).relation i δ)) hclosed
      ((P.constraint r₀).withRelation_weakerThan_of_strict (hinj r₀) hstrict)
  obtain ⟨row, hrow, _, hrowDomains, hrowj⟩ :=
    hone r₀ j (a ((P.constraint r₀).scope j)) (hdomains _)
  obtain ⟨v, hvDomains, hvRow, hav⟩ := binary_reduced_coordinate_repair hij hcover
    (fun q => domains ((P.constraint r₀).scope q))
    (chosenStableCover_stable (F.irreducibleAt p)) (fun q => a ((P.constraint r₀).scope q)) hext
    ⟨row, hrow, hrowDomains, hrowj⟩
  have hfull : Function.update a x v ∈ P.restrictedSolutions domains := by
    refine ⟨?_, ?_⟩
    · intro r
      by_cases hr : r = r₀
      · subst r
        change (fun q => Function.update a x v ((P.constraint r₀).scope q)) ∈ (P.constraint r₀).relation
        rw [(P.constraint r₀).scopeTuple_update (hinj r₀)]
        exact hvRow
      · by_cases hx : x ∈ (P.constraint r).scopeVariables
        · obtain ⟨arg, harg⟩ := hx
          let q : OccurrenceAt P x := ⟨⟨r, arg⟩, harg⟩
          have hout : r ∉ F.componentConstraints root := by
            intro hrcomp
            obtain ⟨q', hq'⟩ := F.componentList_occurrence_preimage root q hrcomp
            have hleaf' := hleaf q'.val.constraint ⟨q'.val.argument, q'.property⟩
            have hindex := congrArg (fun o : OccurrenceAt P x => o.val.constraint) hq'
            change (F.componentList root).get q'.val.constraint = r at hindex
            rw [hleaf'] at hindex
            exact hr hindex.symm
          have hlt := F.outside_congruence_strict_of_linked_forks root hk hcycle hlinked
            p q hp hpmin hadj hout
          have hpair : (F.congruenceAt q).setoid.r (a x) v :=
            chosenStableCover_subset_congruence (F.irreducibleAt p) hlt hav
          exact F.update_at_occurrence q (hinj r) a v (ha.1 r hr) hpair
        · exact (P.constraint r).satisfies_update_of_not_occurs a v hx (ha.1 r hr)
    · intro y
      by_cases hy : y = x
      · subst y
        simpa only [Function.update_self] using hvDomains
      · simpa only [Function.update_of_ne hy] using hdomains y
  rw [hc.unsatisfiable] at hfull
  exact hfull

theorem component_all_min_variables_impossible [Fintype X]
    (root : Fin m) (hk : 0 < k)
    (hcycle : P.IsPathCycleConsistent) (hinj : ∀ j, Function.Injective (P.constraint j).scope)
    (hlinked : ∀ j : Fin (F.componentList root).length,
      ∀ i : ((F.componentSystem root).constraint j).Index,
        (F.componentSystem root).LinkedPairs (((F.componentSystem root).constraint j).scope i)
            (((F.componentSystem root).constraint j).scope i) =
          coordinateFork ((F.componentSystem root).constraint j).relation i)
    (hadj : ∀ r : Fin (F.componentList root).length,
      ∀ i : ((F.componentSystem root).constraint r).Index,
        ∀ c ∈ F.firstCharacteristic (((F.componentSystem root).constraint r).scope i),
          ∀ d ∈ F.firstCharacteristic (((F.componentSystem root).constraint r).scope i), AreAdjacent c d)
    {domains : ∀ x, Set (A x)} (hone : P.IsOneConsistentOn domains) (hcr : P.IsCrucial w domains)
    (r₀ : Fin (F.componentList root).length) (i₀ : ((F.componentSystem root).constraint r₀).Index)
    (hall : ∀ r : Fin (F.componentList root).length,
      ∀ i : ((F.componentSystem root).constraint r).Index,
        ((F.componentSystem root).constraint r).scope i ∈ F.componentMinVariables root) : False := by
  obtain ⟨x, r, hocc, hleaf⟩ := F.component_exists_single_constraint_variable root hcycle hinj hlinked hcr r₀ i₀
  obtain ⟨i, hi⟩ := hocc
  apply F.crucial_binary_component_leaf_impossible root hk hcycle hinj hlinked r i
  · intro s hs
    exact hleaf s (hi ▸ hs)
  · exact hall r i
  · exact hadj r i
  · exact hone
  · exact hcr.constraint ((F.componentList root).get r)

end ImpDichotomy.CSP.Heterogeneous.ForkData
