import ImpDichotomy.Semantics

/-!
# Computable connected components on numbered finite graphs

The input vertices are exactly `Fin m`, with symmetric loopless Boolean
adjacency. Searching walks of length at most `m` decides actual reachability,
because every reachable pair has a simple path of length less than `m`.
The least reachable vertex canonically represents each component. All data
constructors are computable and use no classical quotient enumeration.

The search depth and data cardinalities are bounded here; machine running time
and implementation by a more efficient matrix closure remain separate.
-/

namespace ImpDichotomy.Algorithm

structure FiniteBoolGraph (m : ℕ) where
  adj : Fin m → Fin m → Bool
  symmetric : ∀ u v, adj u v = adj v u
  loopless : ∀ v, adj v v = false

namespace FiniteBoolGraph

variable {m : ℕ} (G : FiniteBoolGraph m)

def graph : SimpleGraph (Fin m) where
  Adj u v := G.adj u v = true
  symm := by intro u v h; rwa [G.symmetric v u]
  loopless := by intro u; simp [G.loopless]

def reachWithin : ℕ → Fin m → Fin m → Bool
  | 0, u, v => decide (u = v)
  | n + 1, u, v => reachWithin n u v ||
    (List.finRange m).any (fun w => G.adj u w && reachWithin n w v)

theorem reachWithin_refl (n : ℕ) (u : Fin m) : G.reachWithin n u u = true := by
  induction n with
  | zero => simp [reachWithin]
  | succ n ih =>
    simp only [reachWithin, Bool.or_eq_true]
    exact Or.inl ih

theorem reachWithin_sound (n : ℕ) (u v : Fin m) (h : G.reachWithin n u v = true) :
    G.graph.Reachable u v := by
  induction n generalizing u v with
  | zero =>
    have heq : u = v := by simpa only [reachWithin, decide_eq_true_eq] using h
    subst v
    exact SimpleGraph.Reachable.refl u
  | succ n ih =>
    simp only [reachWithin, Bool.or_eq_true, List.any_eq_true, Bool.and_eq_true] at h
    rcases h with h | ⟨w, hw, hadj, hrest⟩
    · exact ih u v h
    · exact (SimpleGraph.Adj.reachable hadj).trans (ih w v hrest)

theorem walk_reachWithin {u v : Fin m} (p : G.graph.Walk u v) (fuel : ℕ)
    (h : p.length ≤ fuel) : G.reachWithin fuel u v = true := by
  induction p generalizing fuel with
  | nil => exact G.reachWithin_refl fuel _
  | @cons u w v hadj p ih =>
    cases fuel with
    | zero => simp at h
    | succ fuel =>
      simp only [reachWithin, Bool.or_eq_true, List.any_eq_true, Bool.and_eq_true]
      refine Or.inr ⟨w, by simp, hadj, ih fuel ?_⟩
      simpa only [SimpleGraph.Walk.length_cons, Nat.add_le_add_iff_right] using h

/-- Exactly `m` bounded-extension levels suffice, including zero vertices. -/
def reachable (u v : Fin m) : Bool := G.reachWithin m u v

theorem reachable_iff (u v : Fin m) : G.reachable u v = true ↔ G.graph.Reachable u v := by
  constructor
  · exact G.reachWithin_sound m u v
  · intro h
    obtain ⟨p, hp⟩ := h.exists_isPath
    have hlength : p.length < m := by simpa using hp.length_lt
    exact G.walk_reachWithin p m hlength.le

theorem reachable_refl (u : Fin m) : G.reachable u u = true := G.reachWithin_refl m u

theorem reachable_symm {u v : Fin m} (h : G.reachable u v = true) : G.reachable v u = true :=
  (G.reachable_iff v u).mpr ((G.reachable_iff u v).mp h).symm

theorem reachable_trans {u v w : Fin m} (huv : G.reachable u v = true)
    (hvw : G.reachable v w = true) : G.reachable u w = true :=
  (G.reachable_iff u w).mpr (((G.reachable_iff u v).mp huv).trans ((G.reachable_iff v w).mp hvw))

def componentVertices (u : Fin m) : Finset (Fin m) :=
  Finset.univ.filter (fun v => G.reachable u v = true)

@[simp]
theorem mem_componentVertices (u v : Fin m) : v ∈ G.componentVertices u ↔ G.reachable u v = true := by
  simp [componentVertices]

theorem componentVertices_nonempty (u : Fin m) : (G.componentVertices u).Nonempty :=
  ⟨u, (G.mem_componentVertices u u).mpr (G.reachable_refl u)⟩

def representative (u : Fin m) : Fin m :=
  (G.componentVertices u).min' (G.componentVertices_nonempty u)

theorem representative_reachable (u : Fin m) : G.reachable u (G.representative u) = true := by
  apply (G.mem_componentVertices u _).mp
  exact Finset.min'_mem _ _

theorem representative_le_of_reachable (u v : Fin m) (h : G.reachable u v = true) :
    G.representative u ≤ v :=
  Finset.min'_le _ v ((G.mem_componentVertices u v).mpr h)

theorem representative_le_self (u : Fin m) : G.representative u ≤ u :=
  G.representative_le_of_reachable u u (G.reachable_refl u)

theorem representative_eq_of_reachable {u v : Fin m} (h : G.reachable u v = true) :
    G.representative u = G.representative v := by
  apply le_antisymm
  · exact G.representative_le_of_reachable u _ (G.reachable_trans h (G.representative_reachable v))
  · exact G.representative_le_of_reachable v _
      (G.reachable_trans (G.reachable_symm h) (G.representative_reachable u))

theorem representative_eq_iff (u v : Fin m) :
    G.representative u = G.representative v ↔ G.reachable u v = true := by
  constructor
  · intro h
    have hu := G.representative_reachable u
    rw [h] at hu
    exact G.reachable_trans hu (G.reachable_symm (G.representative_reachable v))
  · exact G.representative_eq_of_reachable

theorem representative_eq_iff_component_eq (u v : Fin m) :
    G.representative u = G.representative v ↔
      G.graph.connectedComponentMk u = G.graph.connectedComponentMk v := by
  rw [G.representative_eq_iff, G.reachable_iff, SimpleGraph.ConnectedComponent.eq]

@[simp]
theorem representative_idempotent (u : Fin m) :
    G.representative (G.representative u) = G.representative u :=
  (G.representative_eq_of_reachable (G.representative_reachable u)).symm

/-- Least-index representatives are enumerated by an executable finite filter. -/
def representatives : Finset (Fin m) := Finset.univ.filter (fun r => G.representative r = r)

@[simp]
theorem mem_representatives (r : Fin m) : r ∈ G.representatives ↔ G.representative r = r := by
  simp [representatives]

theorem representative_mem (u : Fin m) : G.representative u ∈ G.representatives := by simp

theorem representatives_card_le : G.representatives.card ≤ m := by
  have h := Finset.card_le_card (Finset.subset_univ G.representatives)
  simpa using h

/-- An explicit ordered list is also available for numbering component rows,
without converting a finite set to a list by classical choice. -/
def representativeList : List (Fin m) :=
  (List.finRange m).filter (fun r => decide (G.representative r = r))

@[simp]
theorem mem_representativeList (r : Fin m) : r ∈ G.representativeList ↔ r ∈ G.representatives := by
  simp [representativeList, G.mem_representatives]

theorem representativeList_nodup : G.representativeList.Nodup :=
  (List.nodup_finRange m).filter _

theorem representativeList_length_le : G.representativeList.length ≤ m := by
  have h := List.length_filter_le (fun r => decide (G.representative r = r)) (List.finRange m)
  simpa only [List.length_finRange] using h

theorem unique_component_representative (v : Fin m) :
    ∃! r : Fin m, r ∈ G.representatives ∧ G.reachable v r = true := by
  refine ⟨G.representative v, ⟨G.representative_mem v, G.representative_reachable v⟩, ?_⟩
  intro r hr
  have hfix := (G.mem_representatives r).mp hr.1
  exact ((G.representative_eq_of_reachable hr.2).trans hfix).symm

theorem mem_representatives_iff_least (r : Fin m) :
    r ∈ G.representatives ↔ ∀ v : Fin m, G.reachable r v = true → r ≤ v := by
  rw [G.mem_representatives]
  constructor
  · intro h v hv
    simpa only [h] using G.representative_le_of_reachable r v hv
  · intro h
    exact le_antisymm (G.representative_le_self r) (h _ (G.representative_reachable r))

/-- A concrete `m` by `m` Boolean reachability table. -/
def reachabilityRows : List (List Bool) :=
  List.ofFn (fun u : Fin m => List.ofFn (fun v : Fin m => G.reachable u v))

theorem reachabilityRows_length : G.reachabilityRows.length = m := by simp [reachabilityRows]

theorem reachabilityRows_flatten_length : G.reachabilityRows.flatten.length = m * m := by
  simp [reachabilityRows, List.length_flatten, Function.comp_def]

/-- Sign membership in a component; `negative` specifies the negative side
of a later bipartite component equation. -/
def signedComponentCoefficient (negative : Fin m → Bool) (r v : Fin m) : ℚ :=
  if G.reachable r v then if negative v then -1 else 1 else 0

theorem signedComponentCoefficient_values (negative : Fin m → Bool) (r v : Fin m) :
    G.signedComponentCoefficient negative r v = -1 ∨
      G.signedComponentCoefficient negative r v = 0 ∨
      G.signedComponentCoefficient negative r v = 1 := by
  simp only [signedComponentCoefficient]
  cases G.reachable r v <;> cases negative v <;> norm_num

end FiniteBoolGraph

end ImpDichotomy.Algorithm
