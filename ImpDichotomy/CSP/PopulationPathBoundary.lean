import ImpDichotomy.CSP.PopulationInfiniteChildren

/-!
# The last old/new edge of an actual population path

An actual strong path to a child has a last edge from an older organism
to a newly born one.  Projecting its young suffix to the preceding time
strictly increases every strength.  Hence that newly born endpoint is a
friend of a friend of the parent's stronger component.  This is the final
path construction in source8.29, with no assumed boundary witness.
-/

namespace ImpDichotomy.CSP.Population.History

variable {X : Type} (H : History X)

def newAboveFriend (s cutoff : ℕ) (x y : X) : Prop :=
  H.aboveFriend s x y ∧ cutoff ≤ H.birth x ∧ cutoff ≤ H.birth y

theorem exists_last_old_edge (s cutoff : ℕ) {x y : X}
    (hpath : Relation.ReflTransGen (H.aboveFriend s) x y)
    (hxold : H.birth x < cutoff) (hynew : cutoff ≤ H.birth y) :
    ∃ u v, H.aboveFriend s u v ∧ H.birth u < cutoff ∧ cutoff ≤ H.birth v ∧
      Relation.ReflTransGen (H.newAboveFriend s cutoff) v y := by
  revert hynew
  induction hpath with
  | refl => intro h; omega
  | @tail a b _ hab ih =>
      intro hb
      by_cases ha : cutoff ≤ H.birth a
      · obtain ⟨u, v, huv, huold, hvnew, hsuffix⟩ := ih ha
        exact ⟨u, v, huv, huold, hvnew, hsuffix.tail ⟨hab, ha, hb⟩⟩
      · exact ⟨a, b, hab, by omega, hb, Relation.ReflTransGen.refl⟩

theorem new_path_project (s cutoff : ℕ) (hcutoff : 0 < cutoff) {x y : X}
    (hx : s < H.strength x) (hxnew : cutoff ≤ H.birth x)
    (hpath : Relation.ReflTransGen (H.newAboveFriend s cutoff) x y) :
    H.ReachableAbove (s + 1) (H.ancestorAt (cutoff - 1) x) (H.ancestorAt (cutoff - 1) y) := by
  have hfirst : s + 1 < H.strength (H.ancestorAt (cutoff - 1) x) := by
    have hgt := H.strength_ancestorAt_gt (cutoff - 1) x (by omega)
    omega
  have hedge {a b : X} (hab : H.newAboveFriend s cutoff a b) :
      H.aboveFriend (s + 1) (H.ancestorAt (cutoff - 1) a) (H.ancestorAt (cutoff - 1) b) := by
    obtain ⟨hab, ha, hb⟩ := hab
    refine ⟨H.friend_ancestorAt _ hab.1, ?_, ?_⟩
    · have hgt := H.strength_ancestorAt_gt (cutoff - 1) a (by omega)
      have := hab.2.1
      omega
    · have hgt := H.strength_ancestorAt_gt (cutoff - 1) b (by omega)
      have := hab.2.2
      omega
  refine ⟨hfirst, ?_⟩
  induction hpath with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hab ih => exact ih.tail (hedge hab)

theorem child_path_second_neighbor {s : ℕ} {x y : X}
    (hxy : H.ReachableAbove s x y) (hy : 0 < H.birth y) (hparent : H.parent y = x) :
    ∃ u v z, z ∈ H.componentAbove (s + 1) x ∧ H.friend z u ∧ H.friend u v ∧
      H.birth y ≤ H.birth v := by
  have hxold : H.birth x < H.birth y := hparent ▸ H.parent_birth y hy
  obtain ⟨u, v, huv, huold, hvnew, hsuffix⟩ := H.exists_last_old_edge s (H.birth y) hxy.2 hxold (le_refl _)
  have hproject := H.new_path_project s (H.birth y) hy huv.2.2 hvnew hsuffix
  rw [H.ancestorAt_before_birth y hy, hparent] at hproject
  have hfriend := H.friend_ancestorAt (H.birth y - 1) huv.1
  rw [H.ancestorAt_of_le _ u (by omega)] at hfriend
  exact ⟨u, v, H.ancestorAt (H.birth y - 1) v, ReachableAbove.symm H hproject,
    H.friend_symm hfriend, huv.1, hvnew⟩

end ImpDichotomy.CSP.Population.History
