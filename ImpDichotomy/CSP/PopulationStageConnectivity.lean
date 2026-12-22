import ImpDichotomy.CSP.PopulationFriendReplacement

/-!
# Consecutive connected stages connect their actual population history

The final source-9.6 contradiction uses ordinary incidence connectivity
at every stage and one organism common to consecutive stages. It does
not require that the whole cumulative birth prefix be a current stage.
Paths in each actual stage are embedded into the actual all-time
friendship relation, and consecutive overlaps join them. The proved
population theorem then rules out an infinite evolution when finite
friendship follows from the literal replacement conditions.
-/

namespace ImpDichotomy.CSP.Population

variable {X : Type}

def everFriend (edge : ℕ → X → X → Prop) (x y : X) : Prop := ∃ t,edge t x y

theorem stage_path_everFriend (edge : ℕ → X → X → Prop) (t : ℕ) {x y : X}
    (h : Relation.ReflTransGen (edge t) x y) :
    Relation.ReflTransGen (everFriend edge) x y :=
  Relation.ReflTransGen.mono (fun _ _ hab => ⟨t,hab⟩) h

theorem connected_from_stage_zero
    (current : ℕ → Set X) (edge : ℕ → X → X → Prop)
    (hconnected : ∀ t,∀ x∈current t,∀ y∈current t,Relation.ReflTransGen (edge t) x y)
    (hoverlap : ∀ t, (current t ∩ current (t+1)).Nonempty)
    (anchor : X) (hanchor : anchor∈current 0) :
    ∀ t,∀ y∈current t,Relation.ReflTransGen (everFriend edge) anchor y := by
  intro t
  induction t with
  | zero => exact fun y hy => stage_path_everFriend edge 0 (hconnected 0 anchor hanchor y hy)
  | succ t ih =>
    intro y hy
    obtain ⟨z,hzt,hznext⟩ := hoverlap t
    exact (ih z hzt).trans (stage_path_everFriend edge (t+1) (hconnected (t+1) z hznext y hy))

/-- All organisms of the history, not merely the current variables, are
connected through the literal finite-stage incidence paths. -/
theorem everFriend_connected
    (current : ℕ → Set X) (edge : ℕ → X → X → Prop)
    (hconnected : ∀ t,∀ x∈current t,∀ y∈current t,Relation.ReflTransGen (edge t) x y)
    (hoverlap : ∀ t, (current t ∩ current (t+1)).Nonempty)
    (hsymm : ∀ t,Symmetric (edge t))
    (happears : ∀ x,∃ t,x∈current t) :
    ∀ x y,Relation.ReflTransGen (everFriend edge) x y := by
  obtain ⟨anchor,ha,_⟩ := hoverlap 0
  have hsymm : Symmetric (everFriend edge) := fun _ _ ⟨t,ht⟩ => ⟨t,hsymm t ht⟩
  intro x y
  obtain ⟨s,hs⟩ := happears x
  obtain ⟨t,ht⟩ := happears y
  exact (Relation.ReflTransGen.symmetric hsymm
    (connected_from_stage_zero current edge hconnected hoverlap anchor ha s x hs)).trans
      (connected_from_stage_zero current edge hconnected hoverlap anchor ha t y ht)

namespace History

variable (H : History X)

/-- A cover evolution satisfying the source population hypotheses cannot
have every actual stage connected with consecutive nonempty overlap. -/
theorem not_infinite_connected_stages
    (hprefix : ∀ t,Set.Finite {x | H.birth x≤t})
    (bound : ℕ) (hbound : ∀ x,H.strength x≤bound) (hpositive : ∀ x,0<H.strength x)
    (hlocal : ∀ x,Set.Finite {y | H.friend x y})
    (hinfinite : Set.Infinite (Set.univ : Set X))
    (current : ℕ → Set X) (edge : ℕ → X → X → Prop)
    (hconnected : ∀ t,∀ x∈current t,∀ y∈current t,Relation.ReflTransGen (edge t) x y)
    (hoverlap : ∀ t,(current t ∩ current (t+1)).Nonempty)
    (hsymm : ∀ t,Symmetric (edge t)) (happears : ∀ x,∃ t,x∈current t)
    (hfriend : ∀ t x y,edge t x y → H.friend x y) : False := by
  apply H.not_connected hprefix bound hbound hpositive hlocal hinfinite
  intro x y
  exact Relation.ReflTransGen.mono (fun a b ⟨t,ht⟩ => hfriend t a b ht)
    (everFriend_connected current edge hconnected hoverlap hsymm happears x y)

end History
end ImpDichotomy.CSP.Population
