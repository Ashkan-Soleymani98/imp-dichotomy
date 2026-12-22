import ImpDichotomy.CSP.ConstraintTupleExtensions
import ImpDichotomy.CSP.CrucialInstances
import ImpDichotomy.CSP.HeterogeneousRenaming

/-!
# A least table cover satisfies every strict predicate weakening

The weakening may omit or reorder scope variables.  Its actual predicate
is projected to the original tuple coordinates, giving a compatible
strict table extension.  Injectivity of the original scope is the exact
condition needed to realize every tuple as a global assignment.
-/

namespace ImpDichotomy.CSP.Heterogeneous.Constraint

open Algebra Relations

variable {X : Type} {A : X → Type} {k : ℕ}

theorem satisfies_allWeaker_of_least_cover (c : Constraint X A)
    (w : ∀ x, (Fin k → A x) → A x) (hinj : Function.Injective c.scope)
    {S : Set (∀ i, A (c.scope i))}
    (hleast : ∀ T, IsSubuniverse (Relations.productOperation (fun i => w (c.scope i))) T →
      c.relation ⊂ T → S ⊆ T)
    (a : ∀ x, A x) (ha : (fun i => a (c.scope i)) ∈ S) :
    a ∈ c.allWeaker w := by
  classical
  letI (x : X) : Nonempty (A x) := ⟨a x⟩
  intro d hd hweak
  let restrict : (∀ x, A x) → (∀ i, A (c.scope i)) := fun b i => b (c.scope i)
  let T : Set (∀ i, A (c.scope i)) := restrict '' d.predicate
  have hT : IsSubuniverse (Relations.productOperation (fun i => w (c.scope i))) T := by
    intro rows hrows
    have hchoose : ∀ q, ∃ b ∈ d.predicate, restrict b = rows q := hrows
    choose b hb heq using hchoose
    refine ⟨Relations.productOperation w b, predicate_closed hd b hb, ?_⟩
    funext i
    change w (c.scope i) (fun q => b q (c.scope i)) = w (c.scope i) (fun q => rows q i)
    congr 1
    funext q
    exact congrFun (heq q) i
  have hstrict : c.relation ⊂ T := by
    apply Set.ssubset_iff_subset_ne.mpr
    refine ⟨?_, ?_⟩
    · intro t ht
      obtain ⟨b, hb⟩ := c.exists_assignment_realizing hinj t
      have hc : c.Satisfies b := by
        change restrict b ∈ c.relation
        simpa only [show restrict b = t from funext hb] using ht
      exact ⟨b, hweak.1.2 hc, funext hb⟩
    · intro heq
      apply hweak.2
      intro b hb
      have ht : restrict b ∈ T := ⟨b, hb, rfl⟩
      rw [← heq] at ht
      exact ht
  obtain ⟨b, hb, heq⟩ := hleast T hT hstrict ha
  apply (d.satisfies_congr_on_scope (a := b) (b := a) ?_).mp hb
  intro j
  obtain ⟨i, hi⟩ := hweak.1.1 ⟨j, rfl⟩
  have hi' := congrFun heq i
  change b (c.scope i) = a (c.scope i) at hi'
  calc
    b (d.scope j) = castValue hi (b (c.scope i)) := (castValue_assignment hi b).symm
    _ = castValue hi (a (c.scope i)) := congrArg (castValue hi) hi'
    _ = a (d.scope j) := castValue_assignment hi a

end ImpDichotomy.CSP.Heterogeneous.Constraint
