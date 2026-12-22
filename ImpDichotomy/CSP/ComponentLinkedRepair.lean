import ImpDichotomy.CSP.LocalLinkedAssignments
import ImpDichotomy.CSP.ComponentSelectionConsequences
import ImpDichotomy.CSP.NativeMinimalSubdirectRestrictions
import ImpDichotomy.CSP.RectangularRowReplacement

/-!
# The preliminary Case 2 repair in source 9.13, lines 2280--82

Extend the selected critical row at one coordinate by the actual linked
congruence. Cruciality gives a literal reduced weakening solution. Its
rows are locally linked, including the extended row with its actual
existential repair. A reduced subdirect component solution through the
same selected value therefore has linked coordinate values throughout
the component. If all component variables are MinVar and every outside
congruence contains the component linked congruence, rectangularity
glues those values with the original weakening witness to solve the
forbidden original instance. Hence one of the literal source Case 2A/2B
alternatives must occur.
-/

namespace ImpDichotomy.CSP.Heterogeneous.ForkData

open Algebra Relations

variable {X : Type} {A : X → Type} {m k : ℕ} [Fintype X] [DecidableEq X]
  {P : System X A m} [∀ j,DecidableEq (P.constraint j).Index]
  {w : ∀ x,(Fin k → A x) → A x} (F : ForkData P w) [∀ x,Finite (A x)]

theorem false_of_case2_all_minVariables_linked_le_outside
    (root : Fin m) (hk : 0 < k) (hcycle : P.IsPathCycleConsistent)
    (hinj : ∀ j,Function.Injective (P.constraint j).scope)
    (D : ∀ x,Set (A x)) (hcr : P.IsCrucial w D)
    (hsub : IsSubdirectRelation ((F.componentSystem root).restrictDomains D).Solutions)
    (o : Occurrence (F.componentSystem root))
    (hne : congruencePairs ((F.componentForkData root).congruence o)≠
      (F.componentSystem root).LinkedPairs o.var o.var)
    (hall : ∀ x,(F.componentSystem root).Occurs x → x∈F.componentMinVariables root)
    (houtside : ∀ x : F.componentMinVariables root,∀ p : OccurrenceAt P x.val,
      p.val.constraint∉F.componentConstraints root →
        (F.componentForkData root).linkedCongruence hk (F.componentSystem_cycle root hcycle) x.val≤
          F.congruenceAt p) : False := by
  classical
  let Ω := F.componentSystem root
  let G := F.componentForkData root
  let selected := (F.componentList root).get o.constraint
  let L := G.linkedCongruence hk (F.componentSystem_cycle root hcycle) o.var
  have hfork : coordinateFork (P.constraint selected).relation o.argument⊆congruencePairs L :=
    G.coordinateFork_subset_linked o.constraint o.argument
      (fun row _ => Constraint.coherentTuple_of_scope_injective _ (hinj selected) row)
  have hforkne : coordinateFork (P.constraint selected).relation o.argument≠congruencePairs L := hne
  have hstrict := coordinateExtension_strict (F.subdirect selected) o.argument
    (Set.ssubset_iff_subset_ne.mpr ⟨hfork,hforkne⟩)
  have hclosed := coordinateExtension_closed (fun q => w ((P.constraint selected).scope q))
    (F.critical selected).meet_irreducible.closed o.argument (congruencePairs_compatible L)
  obtain ⟨β,hβ,hβD⟩ := (hcr.constraint selected).weakened_solution
  letI : ∀ x,Nonempty (A x) := fun x => ⟨β x⟩
  have hExt : (fun q => β ((P.constraint selected).scope q))∈
      coordinateExtension (P.constraint selected).relation o.argument (congruencePairs L) :=
    hβ.2 ((P.constraint selected).withRelation
      (coordinateExtension (P.constraint selected).relation o.argument (congruencePairs L))) hclosed
      ((P.constraint selected).withRelation_weakerThan_of_strict (hinj selected) hstrict)
  have hβLocal : Ω.LocallyLinkedAssignment β := by
    intro j i i'
    by_cases hj : j=o.constraint
    · subst j
      exact coordinateExtension_row_locally_linked o.constraint (hinj selected) o.argument
        (congruencePairs L) (Set.Subset.refl _) (fun q => β ((Ω.constraint o.constraint).scope q)) hExt i i'
    · have hne : (F.componentList root).get j≠selected := by
        intro heq
        exact hj ((F.componentList_nodup root).get_inj_iff.mp heq)
      exact ⟨.step j i i',fun q => β ((Ω.constraint j).scope q),hβ.1 _ hne,
        fun q q' h => castValue_assignment h β,rfl,rfl⟩
  obtain ⟨γ,hγ,hγpin⟩ := hsub o.var ⟨β o.var,hβD o.var⟩
  let g : ∀ x,A x := fun x => (γ x).val
  have hg : g∈Ω.Solutions := hγ
  have hpin : β o.var=g o.var := (congrArg Subtype.val hγpin).symm
  have hlinked (x : X) (hx : Ω.Occurs x) : (β x,g x)∈Ω.LinkedPairs x x := by
    obtain ⟨path⟩ := G.path_between_occurring_of_connected (F.componentForkData_connected root)
      (show Ω.Occurs o.var from ⟨⟨o,rfl⟩⟩) hx
    exact path.crossAssignment_linked_of_anchor hβLocal (Ω.locallyLinkedAssignment_of_solution hg) hpin
  let φ : ∀ x,A x := fun x => if Ω.Occurs x then g x else β x
  have hφ : φ∈P.restrictedSolutions D := by
    refine ⟨?_,?_⟩
    · intro j
      by_cases hj : j∈F.componentConstraints root
      · obtain ⟨s,hs⟩ := List.mem_iff_get.mp ((F.mem_componentList root j).mpr hj)
        have hgj : (P.constraint j).Satisfies g := hs ▸ hg s
        apply ((P.constraint j).satisfies_congr_on_scope (a := g) (b := φ) ?_).mp hgj
        intro i
        obtain ⟨q,_⟩ := F.componentList_occurrence_preimage root (OccurrenceAt.argument P j i) hj
        exact (if_pos (show Ω.Occurs ((P.constraint j).scope i) from ⟨q⟩)).symm
      · have hjne : j≠selected := by
          intro heq
          exact hj (heq.symm ▸ (F.mem_componentList root selected).mp (List.get_mem _ o.constraint))
        apply (P.constraint j).satisfies_of_coordinateForks (F.rectangular j) (hβ.1 j hjne)
        intro i
        let x := (P.constraint j).scope i
        by_cases hx : Ω.Occurs x
        · have hxMin := hall x hx
          let p := OccurrenceAt.argument P j i
          have hp := houtside ⟨x,hxMin⟩ p hj (β x) (g x) (hlinked x hx)
          change (β x,φ x)∈coordinateFork (P.constraint j).relation i
          change (β x,(if Ω.Occurs x then g x else β x))∈coordinateFork (P.constraint j).relation i
          rw [if_pos hx]
          exact hp
        · change (β x,(if Ω.Occurs x then g x else β x))∈coordinateFork (P.constraint j).relation i
          rw [if_neg hx]
          exact coordinateFork_refl (F.subdirect j) i (β x)
    · intro x
      dsimp only [φ]
      split_ifs
      · exact (γ x).property
      · exact hβD x
  exact (show φ∉(∅ : Set (∀ x,A x)) from fun h => h) ((hcr.constraint selected).unsatisfiable ▸ hφ)

theorem case2_branch_of_reduced_subdirect
    (root : Fin m) (hk : 0 < k) (hcycle : P.IsPathCycleConsistent)
    (hinj : ∀ j,Function.Injective (P.constraint j).scope)
    (D : ∀ x,Set (A x)) (hcr : P.IsCrucial w D)
    (hsub : IsSubdirectRelation ((F.componentSystem root).restrictDomains D).Solutions)
    (hcase : ¬∀ j : Fin (F.componentList root).length,
      ∀ i : ((F.componentSystem root).constraint j).Index,
        (F.componentSystem root).LinkedPairs (((F.componentSystem root).constraint j).scope i)
            (((F.componentSystem root).constraint j).scope i)=
          coordinateFork ((F.componentSystem root).constraint j).relation i) :
    (∃ z,(F.componentSystem root).Occurs z ∧ z∉F.componentMinVariables root) ∨
      ∃ x : F.componentMinVariables root,∃ p : OccurrenceAt P x.val,
        p.val.constraint∉F.componentConstraints root ∧
        ¬(F.componentForkData root).linkedCongruence hk (F.componentSystem_cycle root hcycle) x.val≤
          F.congruenceAt p := by
  classical
  by_cases hnonmin : ∃ z,(F.componentSystem root).Occurs z ∧ z∉F.componentMinVariables root
  · exact Or.inl hnonmin
  · apply Or.inr
    by_contra hnone
    have hall : ∀ x,(F.componentSystem root).Occurs x → x∈F.componentMinVariables root := by
      intro x hx
      by_contra hnot
      exact hnonmin ⟨x,hx,hnot⟩
    have houtside : ∀ x : F.componentMinVariables root,∀ p : OccurrenceAt P x.val,
        p.val.constraint∉F.componentConstraints root →
          (F.componentForkData root).linkedCongruence hk (F.componentSystem_cycle root hcycle) x.val≤
            F.congruenceAt p := by
      intro x p hp
      by_contra hbad
      exact hnone ⟨x,p,hp,hbad⟩
    push_neg at hcase
    obtain ⟨j,i,hne⟩ := hcase
    exact F.false_of_case2_all_minVariables_linked_le_outside root hk hcycle hinj D hcr hsub
      ⟨j,i⟩ (fun h => hne h.symm) hall houtside

end ImpDichotomy.CSP.Heterogeneous.ForkData
