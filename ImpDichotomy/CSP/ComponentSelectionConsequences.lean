import ImpDichotomy.CSP.LinkedConnectedSelections
import ImpDichotomy.CSP.ComponentLinkedCongruences
import ImpDichotomy.CSP.NativeScopedFragmentation

/-!
# Actual component alternatives used by the source-9.6 process

An actual proper constraint selection of a crucial instance has an
actual solution in the forbidden domains, using the deletion witness for
an omitted constraint. The complete adjacency component is proper when
the original graph is disconnected. Its connected fork graph supplies
ordinary incidence paths, so irreducibility makes any nonlinked component
subdirect. A linked nonsubdirect component yields the literal terminal
selection consumed by source 9.7.

The proof uses the actual projected subinstance of the physical scoped
adapter. It does not assume the whole crucial instance is subdirect.
-/

namespace ImpDichotomy.CSP.Heterogeneous

open Algebra Relations

variable {X : Type} {A : X → Type} {m r : ℕ}

theorem System.IsCrucial.selected_restrictedSolutions_nonempty_of_omits
    {P : System X A m} [∀ j,DecidableEq (P.constraint j).Index]
    {w : ∀ x,(Fin r → A x) → A x} {D : ∀ x,Set (A x)}
    (hcr : P.IsCrucial w D) {l : ℕ} (indices : Fin l → Fin m)
    (omitted : Fin m) (homit : ∀ j,indices j≠omitted) :
    ((P.selectConstraints indices).restrictedSolutions D).Nonempty := by
  obtain ⟨a,ha,haD⟩ := (hcr.constraint omitted).weakened_solution
  exact ⟨a,fun j => ha.1 (indices j) (homit j),haD⟩

theorem ForkData.incidence_connected_of_connected
    {P : System X A m} [∀ j,DecidableEq (P.constraint j).Index]
    {w : ∀ x,(Fin r → A x) → A x} (F : ForkData P w) (hF : F.IsConnected) (j s : Fin m) :
    Relation.ReflTransGen P.SharesVariable j s :=
  Relation.ReflTransGen.mono (fun _ _ ⟨i,i',⟨H⟩⟩ => ⟨i,i',H.same_var⟩) (hF j s)

theorem ForkData.path_between_occurring_of_connected
    {P : System X A m} [∀ j,DecidableEq (P.constraint j).Index]
    {w : ∀ x,(Fin r → A x) → A x} (F : ForkData P w) (hF : F.IsConnected)
    {x y : X} (hx : P.Occurs x) (hy : P.Occurs y) : Nonempty (ConstraintPath P x y) := by
  obtain ⟨⟨j,i⟩,hi⟩ := hx
  obtain ⟨⟨s,i'⟩,hi'⟩ := hy
  obtain ⟨path⟩ := P.path_of_incidence_connected (F.incidence_connected_of_connected hF j s) i i'
  exact ⟨(ConstraintPath.transport hi.symm).append (path.append (.transport hi'))⟩

namespace ForkData

variable {P : System X A m} [∀ j,DecidableEq (P.constraint j).Index]
  {w : ∀ x,(Fin r → A x) → A x} (F : ForkData P w)

theorem componentList_length_pos (root : Fin m) : 0 < (F.componentList root).length := by
  obtain ⟨i,_⟩ := List.mem_iff_get.mp (F.componentList_root root)
  exact Nat.zero_lt_of_lt i.isLt

theorem exists_outside_component (hnot : ¬F.IsConnected) (root : Fin m) :
    ∃ j,j∉F.componentConstraints root := by
  by_contra hnone
  have hfull : ∀ j,j∈F.componentConstraints root := by
    intro j
    by_contra hj
    exact hnone ⟨j,hj⟩
  apply hnot
  intro j s
  exact Relation.ReflTransGen.lift Subtype.val (fun _ _ h => h)
    (F.componentSubtype_connected root ⟨j,hfull j⟩ ⟨s,hfull s⟩)

theorem component_restrictedSolutions_nonempty_of_crucial_not_connected
    {D : ∀ x,Set (A x)} (hcr : P.IsCrucial w D) (hnot : ¬F.IsConnected) (root : Fin m) :
    ((F.componentSystem root).restrictedSolutions D).Nonempty := by
  obtain ⟨j,hj⟩ := F.exists_outside_component hnot root
  apply hcr.selected_restrictedSolutions_nonempty_of_omits (F.componentList root).get j
  intro i heq
  have hmem := (F.mem_componentList root _).mp (List.get_mem _ i)
  exact hj (heq ▸ hmem)

noncomputable def component_nonsubdirect_linkedSelection (root : Fin m)
    (hlinked : (F.componentSystem root).IsLinked)
    (hnot : ¬IsSubdirectRelation (F.componentSystem root).Solutions) :
    NonSubdirectLinkedConnectedSelection P w where
  count := (F.componentList root).length
  positive := F.componentList_length_pos root
  indices := (F.componentList root).get
  forks := F.componentForkData root
  connected := F.componentForkData_connected root
  linked := hlinked
  not_subdirect := hnot

end ForkData

section Physical

variable {D : Type} [Fintype X] [DecidableEq X] [Fintype D] [DecidableEq D]
  {B : X → Finset D} {P : System X (fun x => (B x : Set D)) m}

theorem System.selected_toScoped_isProjectedSubinstance
    (P : System X (fun x => (B x : Set D)) m) {l : ℕ} (indices : Fin l → Fin m) :
    (P.selectConstraints indices).toScoped.IsProjectedSubinstance P.toScoped := by
  refine ⟨Finset.Subset.refl _,fun _ _ => rfl,?_⟩
  intro c hc
  obtain ⟨j,rfl⟩ := List.mem_ofFn.mp hc
  refine ⟨(P.constraint (indices j)).toScoped,List.mem_ofFn.mpr ⟨indices j,rfl⟩,
    (P.constraint (indices j)).toScoped.scope,?_⟩
  exact (P.constraint (indices j)).toScoped.project_self_of_admissible B
    (fun _ hf => (P.constraint (indices j)).toScoped_table_admissible hf)

theorem ForkData.component_subdirect_of_irreducible_not_linked
    [∀ j,DecidableEq (P.constraint j).Index]
    {w : ∀ x,(Fin r → (B x : Set D)) → (B x : Set D)} (F : ForkData P w)
    (hirr : P.toScoped.IsIrreducible) (root : Fin m)
    (hnot : ¬(F.componentSystem root).IsLinked) :
    IsSubdirectRelation (F.componentSystem root).Solutions := by
  let Q := F.componentSystem root
  have hpaths : ∀ {x y},Q.Occurs x → Q.Occurs y → Nonempty (ConstraintPath Q x y) :=
    fun hx hy => (F.componentForkData root).path_between_occurring_of_connected
      (F.componentForkData_connected root) hx hy
  rcases hirr Q.toScoped (P.selected_toScoped_isProjectedSubinstance (F.componentList root).get) with
    hfrag | hlinked | hsub
  · exact (Q.toScoped_not_fragmented_of_paths hpaths hfrag).elim
  · exact (hnot (Q.native_isLinked_of_toScoped_isLinked hlinked)).elim
  · exact Q.toScoped_hasSubdirectSolutions_iff.mp hsub

end Physical
end ImpDichotomy.CSP.Heterogeneous
