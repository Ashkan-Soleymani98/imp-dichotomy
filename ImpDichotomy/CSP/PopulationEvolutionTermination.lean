import ImpDichotomy.CSP.PopulationBirths
import ImpDichotomy.CSP.CrucialPopulationConnectivity

/-!
# The complete population contradiction for a cover evolution

This is the counting and connectivity end of Zhuk's Theorem 9.6. The
organism type is the actual disjoint union of the finite birth batches.
Finite prefixes and infinitude are proved from those batches. The
literal eventual friendship replacement conditions prove local
finiteness, and connected overlapping current stages connect the full
history. The proved source-8.29 theorem then gives the contradiction.

The construction of a T2/T3 trace and its specific characteristic and
friendship inequalities is deliberately not replaced by an existence
principle here. Those are the remaining concrete inputs of this leaf.
-/

namespace ImpDichotomy.CSP.Population.History

variable {X : Type} (H : History X)

theorem not_infinite_connected_replacing_stages
    (hprefix : ∀ t,Set.Finite {x | H.birth x≤t})
    (bound : ℕ) (hbound : ∀ x,H.strength x≤bound) (hpositive : ∀ x,0<H.strength x)
    (hinfinite : Set.Infinite (Set.univ : Set X))
    (cutoff : X → ℕ) (N : X → ℕ → X → Prop)
    (hborn : ∀ x t y,N x t y → H.birth y≤t)
    (hold : ∀ x u,cutoff x≤u → ∀ z,H.birth z≤u → N x (u+1) z → N x u z)
    (hparent : ∀ x y,cutoff x<H.birth y → N x (H.birth y) y →
      N x (H.birth y-1) (H.parent y))
    (hremove : ∀ x y,cutoff x<H.birth y → N x (H.birth y) y →
      ¬N x (H.birth y) (H.parent y))
    (hfriends : ∀ x y,H.friend x y → H.birth y≤cutoff x ∨ y∈seenAfter (N x) (cutoff x))
    (current : ℕ → Set X) (edge : ℕ → X → X → Prop)
    (hconnected : ∀ t,∀ x∈current t,∀ y∈current t,Relation.ReflTransGen (edge t) x y)
    (hoverlap : ∀ t,(current t ∩ current (t+1)).Nonempty)
    (hsymm : ∀ t,Symmetric (edge t)) (happears : ∀ x,∃ t,x∈current t)
    (hfriend : ∀ t x y,edge t x y → H.friend x y) : False :=
  H.not_infinite_connected_stages hprefix bound hbound hpositive
    (fun x => H.friends_finite_of_eventual_replacement hprefix bound hbound x (cutoff x)
      (hborn x) (hold x) (hparent x) (hremove x) (hfriends x))
    hinfinite current edge hconnected hoverlap hsymm happears hfriend

end ImpDichotomy.CSP.Population.History

namespace ImpDichotomy.CSP.Population.Births

theorem not_connected_replacing_birth_evolution
    (count : ℕ → ℕ) (H : History (Organism count))
    (hbirth : ∀ x,H.birth x=birth x)
    (hbirths : ∀ t,∃ s,t<s ∧ 0<count s)
    (bound : ℕ) (hbound : ∀ x,H.strength x≤bound) (hpositive : ∀ x,0<H.strength x)
    (cutoff : Organism count → ℕ) (N : Organism count → ℕ → Organism count → Prop)
    (hborn : ∀ x t y,N x t y → H.birth y≤t)
    (hold : ∀ x u,cutoff x≤u → ∀ z,H.birth z≤u → N x (u+1) z → N x u z)
    (hparent : ∀ x y,cutoff x<H.birth y → N x (H.birth y) y →
      N x (H.birth y-1) (H.parent y))
    (hremove : ∀ x y,cutoff x<H.birth y → N x (H.birth y) y →
      ¬N x (H.birth y) (H.parent y))
    (hfriends : ∀ x y,H.friend x y → H.birth y≤cutoff x ∨ y∈History.seenAfter (N x) (cutoff x))
    (current : ℕ → Set (Organism count)) (edge : ℕ → Organism count → Organism count → Prop)
    (hconnected : ∀ t,∀ x∈current t,∀ y∈current t,Relation.ReflTransGen (edge t) x y)
    (hoverlap : ∀ t,(current t ∩ current (t+1)).Nonempty)
    (hsymm : ∀ t,Symmetric (edge t)) (happears : ∀ x,∃ t,x∈current t)
    (hfriend : ∀ t x y,edge t x y → H.friend x y) : False := by
  have hprefix : ∀ t,Set.Finite {x | H.birth x≤t} := by
    intro t
    have heq : {x | H.birth x≤t}={x | birth x≤t} := by
      ext x
      change H.birth x≤t ↔ birth x≤t
      rw [hbirth x]
    rw [heq]
    exact prefix_finite count t
  exact H.not_infinite_connected_replacing_stages hprefix bound hbound hpositive
    (infinite_of_unbounded_births count hbirths) cutoff N hborn hold hparent hremove hfriends
    current edge hconnected hoverlap hsymm happears hfriend

end ImpDichotomy.CSP.Population.Births
