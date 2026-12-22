import ImpDichotomy.CSP.CoveredGlobalBridges

/-!
# Coordinate forks are actual links on coherent constraint tables

The direct witness theorem for covered global bridges is converted to the
source's inequality of coordinate and linked congruences.  Table coherence
is automatic when the original constraint scope is injective.  The
explicit coherence condition is necessary for the raw repeated-scope
representation: incoherent raw rows are never valid path witnesses.
-/

namespace ImpDichotomy.CSP.Heterogeneous

open Algebra

variable {X : Type} {A : X → Type} {m k : ℕ} {P : System X A m}

/-- Injective scopes make every raw table tuple coherent. -/
theorem Constraint.coherentTuple_of_scope_injective (c : Constraint X A)
    (hinj : Function.Injective c.scope) (t : ∀ i, A (c.scope i)) : c.CoherentTuple t := by
  intro i i' h
  have hii' := hinj h
  subst i'
  have hh : h = rfl := Subsingleton.elim _ _
  rw [hh]
  rfl

variable [∀ j : Fin m, DecidableEq (P.constraint j).Index]
    {w : ∀ x, (Fin k → A x) → A x} (F : ForkData P w)

namespace ForkData

include F

/-- A critical subdirect relation with an argument has a distinct second
argument; a unary subdirect relation cannot be essential. -/
theorem exists_other_argument [∀ x, Finite (A x)] (j : Fin m) (i : (P.constraint j).Index) :
    ∃ i', i' ≠ i := by
  classical
  by_contra hnone
  have hall : ∀ i' : (P.constraint j).Index, i' = i := by
    intro i'
    by_contra hne
    exact hnone ⟨i', hne⟩
  obtain ⟨a, ha, _⟩ := Relations.isEssential_iff_exists_essentialTuple.mp (F.critical j).isEssential
  obtain ⟨t, ht, hti⟩ := F.subdirect j i (a i)
  have heq : t = a := by
    funext i'
    rw [hall i']
    exact hti
  exact ha (heq ▸ ht)

/-- A fork pair is linked by the explicit two-step path through another
argument, using both actual coherent fork-witness tuples. -/
theorem coordinateFork_subset_linked [∀ x, Finite (A x)]
    (j : Fin m) (i : (P.constraint j).Index)
    (hcoh : ∀ t ∈ (P.constraint j).relation, (P.constraint j).CoherentTuple t) :
    Relations.coordinateFork (P.constraint j).relation i ⊆
      P.LinkedPairs ((P.constraint j).scope i) ((P.constraint j).scope i) := by
  classical
  obtain ⟨i', hi'⟩ := F.exists_other_argument j i
  rintro ⟨a, b⟩ ⟨t, ht, hti, hup⟩
  refine ⟨(ConstraintPath.step j i i').append (.step j i' i), t i',
    ⟨t, ht, hcoh t ht, hti, rfl⟩, ?_⟩
  refine ⟨Function.update t i b, hup, hcoh _ hup, ?_, Function.update_self _ _ _⟩
  exact Function.update_of_ne hi' _ _

/-- Exact source 8.22(2) for actual coherent constraint tables.  All bridge
construction, strict optimal growth, cover construction and path lifting
are proved internally. -/
theorem global_cover_bridge_of_coordinate_linked_ne [∀ x, Finite (A x)]
    (hcycle : P.IsPathCycleConsistent) (hconnected : F.IsConnected)
    (hw : ∀ x, IsWeakNearUnanimity (w x)) (hk : 2 ≤ k)
    (p₀ : Occurrence P)
    (hcoh : ∀ t ∈ (P.constraint p₀.constraint).relation,
      (P.constraint p₀.constraint).CoherentTuple t)
    (hne : Relations.congruencePairs (F.congruence p₀) ≠ P.LinkedPairs p₀.var p₀.var)
    {x y : X} (p : OccurrenceAt P x) (q : OccurrenceAt P y) :
    ∃ B : Set ((A x × A x) × (A y × A y)),
      Relations.IsBridge (F.congruenceAt p) (F.congruenceAt q) B ∧
      F.coveredSystem.LinkedPairs x y ⊆ Relations.bridgeDiagonal B := by
  have hsub : Relations.congruencePairs (F.congruence p₀) ⊆ P.LinkedPairs p₀.var p₀.var :=
    F.coordinateFork_subset_linked p₀.constraint p₀.argument hcoh
  obtain ⟨⟨a, b⟩, hlinked, hout⟩ := Set.exists_of_ssubset
    (Set.ssubset_iff_subset_ne.mpr ⟨hsub, hne⟩)
  exact F.global_cover_bridge_of_linked_witness hcycle hconnected hw hk ⟨p₀, rfl⟩ hlinked hout p q

/-- The usual distinct-variable scope representation discharges coherence
automatically.  Repeated-scope raw tables retain the direct witness form. -/
theorem global_cover_bridge_of_injective_scope [∀ x, Finite (A x)]
    (hcycle : P.IsPathCycleConsistent) (hconnected : F.IsConnected)
    (hw : ∀ x, IsWeakNearUnanimity (w x)) (hk : 2 ≤ k)
    (p₀ : Occurrence P) (hinj : Function.Injective (P.constraint p₀.constraint).scope)
    (hne : Relations.congruencePairs (F.congruence p₀) ≠ P.LinkedPairs p₀.var p₀.var)
    {x y : X} (p : OccurrenceAt P x) (q : OccurrenceAt P y) :
    ∃ B : Set ((A x × A x) × (A y × A y)),
      Relations.IsBridge (F.congruenceAt p) (F.congruenceAt q) B ∧
      F.coveredSystem.LinkedPairs x y ⊆ Relations.bridgeDiagonal B :=
  F.global_cover_bridge_of_coordinate_linked_ne hcycle hconnected hw hk p₀
    (fun t _ => (P.constraint p₀.constraint).coherentTuple_of_scope_injective hinj t) hne p q

end ForkData
end ImpDichotomy.CSP.Heterogeneous
