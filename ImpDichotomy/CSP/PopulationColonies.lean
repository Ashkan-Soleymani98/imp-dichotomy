import ImpDichotomy.CSP.PopulationPathBoundary

/-!
# Growing populations divide into colonies (source8.29)

The actual five source hypotheses force a finite birth prefix to split
into two nonempty parts with no friendship between them.  The maximal
infinite-kids threshold has a finite stronger component.  Local finiteness
bounds the birth dates of its friends' friends, while the proved last-edge
construction supplies such a friend born after that bound.  No population
termination or disconnection principle is supplied as a premise.
-/

namespace ImpDichotomy.CSP.Population.History

variable {X : Type} (H : History X)

def neighbors (R : Set X) : Set X := {y | ∃ x ∈ R, H.friend x y}

theorem neighbors_finite (hlocal : ∀ x, Set.Finite {y | H.friend x y})
    {R : Set X} (hR : R.Finite) : (H.neighbors R).Finite := by
  have hfinite : (⋃ x ∈ R, {y | H.friend x y}).Finite := hR.biUnion (fun x _ => hlocal x)
  apply hfinite.subset
  rintro y ⟨x, hx, hxy⟩
  exact Set.mem_iUnion.mpr ⟨x, Set.mem_iUnion.mpr ⟨hx, hxy⟩⟩

theorem reachableAbove_zero (hpositive : ∀ x, 0 < H.strength x)
    {x y : X} (hpath : Relation.ReflTransGen H.friend x y) : H.ReachableAbove 0 x y := by
  refine ⟨hpositive x, ?_⟩
  induction hpath with
  | refl => exact Relation.ReflTransGen.refl
  | @tail a b _ hab ih => exact ih.tail ⟨hab, hpositive a, hpositive b⟩

theorem exists_infinite_children_zero
    (hprefix : ∀ t, Set.Finite {x : X | H.birth x ≤ t})
    (S : ℕ) (hbound : ∀ x, H.strength x ≤ S) (hpositive : ∀ x, 0 < H.strength x)
    (hinfinite : Set.Infinite (Set.univ : Set X))
    (hconnected : ∀ x y, Relation.ReflTransGen H.friend x y) :
    ∃ x, (H.childrenAbove 0 x).Infinite := by
  obtain ⟨anchor, _⟩ := hinfinite.nonempty
  obtain ⟨x, _, hchildren⟩ := H.infinite_closed_set_has_infinite_children hprefix S hbound
    Set.univ hinfinite anchor (fun _ _ _ => Set.mem_univ _)
  refine ⟨x, hchildren.mono ?_⟩
  rintro y ⟨_, hy, hparent⟩
  exact ⟨hy, hparent, H.reachableAbove_zero hpositive (hconnected x y)⟩

theorem not_connected
    (hprefix : ∀ t, Set.Finite {x : X | H.birth x ≤ t})
    (S : ℕ) (hbound : ∀ x, H.strength x ≤ S) (hpositive : ∀ x, 0 < H.strength x)
    (hlocal : ∀ x, Set.Finite {y | H.friend x y})
    (hinfinite : Set.Infinite (Set.univ : Set X)) :
    ¬∀ x y, Relation.ReflTransGen H.friend x y := by
  classical
  intro hconnected
  let levels : Set ℕ := {s | ∃ x, (H.childrenAbove s x).Infinite}
  have hlevels : levels.Finite := (Set.finite_le_nat S).subset (by
    intro s hs
    obtain ⟨x, hx⟩ := hs
    obtain ⟨y, hy⟩ := hx.nonempty
    have hstrength := ReachableAbove.right_strength H hy.2.2
    have hbounded := hbound y
    change s ≤ S
    omega)
  have hne : levels.Nonempty := ⟨0, H.exists_infinite_children_zero hprefix S hbound hpositive hinfinite hconnected⟩
  obtain ⟨s, hs, hmax⟩ := Set.exists_max_image levels id hlevels hne
  obtain ⟨x, hx⟩ := hs
  have hfiniteChildren : ∀ z, (H.childrenAbove (s + 1) z).Finite := by
    intro z
    by_contra hz
    have hl : s + 1 ∈ levels := ⟨z, hz⟩
    have hle := hmax (s + 1) hl
    change s + 1 ≤ s at hle
    omega
  have hcomponent : (H.componentAbove (s + 1) x).Finite :=
    H.component_finite_of_no_infinite_children hprefix S hbound (s + 1) hfiniteChildren x
  have hneighbors := H.neighbors_finite hlocal (H.neighbors_finite hlocal hcomponent)
  obtain ⟨t, ht⟩ := (hneighbors.image H.birth).bddAbove
  obtain ⟨y, hy⟩ := (hx.diff (hprefix t)).nonempty
  have hlate : t < H.birth y := by
    have hnot : ¬H.birth y ≤ t := hy.2
    omega
  have hchild : y ∈ H.childrenAbove s x := hy.1
  obtain ⟨u, v, z, hz, hzu, huv, hborn⟩ :=
    H.child_path_second_neighbor hchild.2.2 hchild.1 hchild.2.1
  have hv : v ∈ H.neighbors (H.neighbors (H.componentAbove (s + 1) x)) :=
    ⟨u, ⟨z, hz, hzu⟩, huv⟩
  have hvt : H.birth v ≤ t := ht ⟨v, hv, rfl⟩
  omega

/-- Source8.29 with explicit nonempty disjoint colonies and their actual
finite birth prefix.  Birth zero represents the paper's first moment. -/
theorem exists_disconnected_prefix
    (hprefix : ∀ t, Set.Finite {x : X | H.birth x ≤ t})
    (S : ℕ) (hbound : ∀ x, H.strength x ≤ S) (hpositive : ∀ x, 0 < H.strength x)
    (hlocal : ∀ x, Set.Finite {y | H.friend x y})
    (hinfinite : Set.Infinite (Set.univ : Set X)) :
    ∃ (t : ℕ) (L R : Set X), L.Nonempty ∧ R.Nonempty ∧ Disjoint L R ∧
      L ∪ R = {x | H.birth x ≤ t} ∧ ∀ x ∈ L, ∀ y ∈ R, ¬H.friend x y := by
  classical
  have hnot := H.not_connected hprefix S hbound hpositive hlocal hinfinite
  push_neg at hnot
  obtain ⟨x, y, hxy⟩ := hnot
  let t := max (H.birth x) (H.birth y)
  let L : Set X := {z | H.birth z ≤ t ∧ Relation.ReflTransGen H.friend x z}
  let R : Set X := {z | H.birth z ≤ t ∧ ¬Relation.ReflTransGen H.friend x z}
  refine ⟨t, L, R, ⟨x, le_max_left _ _, Relation.ReflTransGen.refl⟩,
    ⟨y, le_max_right _ _, hxy⟩, ?_, ?_, ?_⟩
  · apply Set.disjoint_left.mpr
    intro z hzL hzR
    exact hzR.2 hzL.2
  · ext z
    constructor
    · rintro (hz | hz) <;> exact hz.1
    · intro hz
      by_cases hreach : Relation.ReflTransGen H.friend x z
      · exact Or.inl ⟨hz, hreach⟩
      · exact Or.inr ⟨hz, hreach⟩
  · intro a ha b hb hab
    exact hb.2 (ha.2.tail hab)

end ImpDichotomy.CSP.Population.History
