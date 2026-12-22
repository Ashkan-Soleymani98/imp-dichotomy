import ImpDichotomy.CSP.ComponentBinaryAcyclicity
import Mathlib.Combinatorics.SimpleGraph.Acyclic

/-!
# The actual binary constraint scope graph is a forest

An edge is witnessed by original argument positions, not a supplied graph
encoding.  A walk avoiding a selected scope edge is translated into an
actual native constraint path avoiding the selected constraint.  The
proved cruciality contradiction then makes every edge a bridge.
-/

namespace ImpDichotomy.CSP.Heterogeneous

open Algebra Relations

variable {X : Type} {A : X → Type} {m k : ℕ} {P : System X A m}

def System.scopeGraph (P : System X A m) : SimpleGraph X where
  Adj x y := x ≠ y ∧ ∃ j : Fin m, ∃ i i' : (P.constraint j).Index,
    (P.constraint j).scope i = x ∧ (P.constraint j).scope i' = y
  symm := by
    rintro x y ⟨hne, j, i, i', hi, hi'⟩
    exact ⟨hne.symm, j, i', i, hi', hi⟩
  loopless := by
    intro x h
    exact h.1 rfl

theorem Constraint.scope_edge_eq_of_binary (c : Constraint X A) {i j p q : c.Index}
    (hcover : ∀ r, r = i ∨ r = j) (hpq : c.scope p ≠ c.scope q) :
    s(c.scope p, c.scope q) = s(c.scope i, c.scope j) := by
  rcases hcover p with rfl | rfl <;> rcases hcover q with rfl | rfl
  · exact (hpq rfl).elim
  · rfl
  · exact Sym2.eq_swap
  · exact (hpq rfl).elim

theorem System.exists_avoiding_path_of_scope_walk (selected : Fin m)
    {i j : (P.constraint selected).Index} (hcover : ∀ q, q = i ∨ q = j)
    {x y : X} (walk : P.scopeGraph.Walk x y) :
    s((P.constraint selected).scope i, (P.constraint selected).scope j) ∉ walk.edges →
      ∃ path : ConstraintPath P x y, path.Avoids selected := by
  induction walk with
  | nil =>
      intro _
      exact ⟨.nil _, True.intro⟩
  | @cons x z y hxz rest ih =>
      intro hnot
      have hparts : s((P.constraint selected).scope i, (P.constraint selected).scope j) ≠ s(x, z) ∧
          s((P.constraint selected).scope i, (P.constraint selected).scope j) ∉ rest.edges := by
        simpa only [SimpleGraph.Walk.edges_cons, List.mem_cons, not_or] using hnot
      obtain ⟨path, hpath⟩ := ih hparts.2
      obtain ⟨hne, r, p, q, hp, hq⟩ := hxz
      have hr : r ≠ selected := by
        intro hrs
        subst r
        have hpq : (P.constraint selected).scope p ≠ (P.constraint selected).scope q := by
          rw [hp, hq]
          exact hne
        have hedge : s(x, z) = s((P.constraint selected).scope i, (P.constraint selected).scope j) := by
          rw [← hp, ← hq]
          exact (P.constraint selected).scope_edge_eq_of_binary hcover hpq
        exact hparts.1 hedge.symm
      refine ⟨(ConstraintPath.transport hp.symm).append
        ((ConstraintPath.step r p q).append ((ConstraintPath.transport hq).append path)), ?_⟩
      exact ⟨True.intro, hr, True.intro, hpath⟩

theorem System.scopeGraph_acyclic_of_no_avoiding_paths
    (hbinary : ∀ r : Fin m, ∀ i j : (P.constraint r).Index,
      (P.constraint r).scope i ≠ (P.constraint r).scope j → ∀ q, q = i ∨ q = j)
    (hno : ∀ r : Fin m, ∀ i j : (P.constraint r).Index,
      (P.constraint r).scope i ≠ (P.constraint r).scope j →
        ∀ path : ConstraintPath P ((P.constraint r).scope i) ((P.constraint r).scope j),
          ¬path.Avoids r) : P.scopeGraph.IsAcyclic := by
  apply SimpleGraph.isAcyclic_iff_forall_adj_isBridge.mpr
  rintro x y ⟨hne, r, i, j, rfl, rfl⟩
  apply SimpleGraph.isBridge_iff_adj_and_forall_walk_mem_edges.mpr
  refine ⟨⟨hne, r, i, j, rfl, rfl⟩, ?_⟩
  intro walk
  by_contra hnot
  obtain ⟨path, hp⟩ := P.exists_avoiding_path_of_scope_walk r (hbinary r i j hne) walk hnot
  exact hno r i j hne path hp

end ImpDichotomy.CSP.Heterogeneous

namespace ImpDichotomy.CSP.Heterogeneous.ForkData

open Algebra Relations

variable {X : Type} {A : X → Type} {m k : ℕ}
  {P : System X A m} [∀ j, DecidableEq (P.constraint j).Index]
  {w : ∀ x, (Fin k → A x) → A x} (F : ForkData P w) [∀ x, Finite (A x)]

theorem component_scopeGraph_acyclic (root : Fin m)
    (hcycle : P.IsPathCycleConsistent) (hinj : ∀ j, Function.Injective (P.constraint j).scope)
    (hlinked : ∀ j : Fin (F.componentList root).length,
      ∀ i : ((F.componentSystem root).constraint j).Index,
        (F.componentSystem root).LinkedPairs (((F.componentSystem root).constraint j).scope i)
            (((F.componentSystem root).constraint j).scope i) =
          coordinateFork ((F.componentSystem root).constraint j).relation i)
    {domains : ∀ x, Set (A x)} (hcr : P.IsCrucial w domains) :
    (F.componentSystem root).scopeGraph.IsAcyclic := by
  apply (F.componentSystem root).scopeGraph_acyclic_of_no_avoiding_paths
  · intro r i j hne
    exact (F.componentForkData root).binary_arguments_of_linked_forks
      (fun j => hinj ((F.componentList root).get j)) hlinked r i j
      (fun h => hne (congrArg ((F.componentSystem root).constraint r).scope h))
  · intro r i j hne path
    exact F.component_no_avoiding_binary_path root hcycle hinj hlinked hcr r
      (fun h => hne (congrArg ((F.componentSystem root).constraint r).scope h)) path

end ImpDichotomy.CSP.Heterogeneous.ForkData
