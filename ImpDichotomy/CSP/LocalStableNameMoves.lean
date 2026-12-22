import ImpDichotomy.CSP.LocalNamedScoreMoves

/-!
# Actual stability persistence and fresh-name separation for local moves

For T2 the selected parent's old name is literally absent. For T3 the
checked source9.14 friendship exclusion applies to the literal old
parent. Both facts are expressed using numeric names, ready for the
physical-name population, without a supplied temporal separation law.
-/

namespace ImpDichotomy.CSP.Population

open Heterogeneous

structure StableNameMove {X Y : Type} (old : FiniteVariableNames X) (next : FiniteVariableNames Y)
    (parent : Y → X) (stable : X → Prop) (nextStable : Y → Prop)
    (nextEdge : Y → Y → Prop) : Prop where
  old_stable : ∀ y,next.name y<old.bound → stable (parent y) → nextStable y
  fresh_separation : ∀ a b c,next.name a<old.bound → stable (parent a) →
    old.bound≤next.name b → next.name c=old.name (parent b) →
      ¬(nextEdge a b ∧ nextEdge a c)

end ImpDichotomy.CSP.Population

namespace ImpDichotomy.CSP.Heterogeneous.ForkData

open Algebra Relations CharacteristicOrder Population

variable {X : Type} {A : X → Type} {m k : ℕ} [Fintype X] [DecidableEq X]
  [∀ x,Nonempty (A x)] {P : System X A m} [∀ j,DecidableEq (P.constraint j).Index]
  {w : ∀ x,(Fin k → A x) → A x} (F : ForkData P w) [∀ x,Finite (A x)]

theorem NormalizedSplitSuccessor.stableNameMove
    {x : X} (p q : OccurrenceAt P x) (D : ∀ x,Set (A x))
    (N : F.NormalizedSplitSuccessor p q D)
    (G : ForkData N.normalized.system (fun y => w (SplitVariable.parent x y)))
    (names : FiniteVariableNames X)
    (hinj : ∀ j,Function.Injective (P.constraint j).scope) (hP : P.IsCrucial w D) :
    StableNameMove names (names.split x) (SplitVariable.parent x) F.IsStable G.IsStable
      N.normalized.system.Friends := by
  constructor
  · intro y hy hstable
    obtain ⟨z,rfl⟩ := (names.split_name_lt_old_bound_iff x y).mp hy
    exact N.stable_old F p q D G hinj hP z hstable
  · intro a b c _ _ hb hc _
    rcases b with i | y
    · change (names.split x).name c=names.name x at hc
      rcases c with j | z
      · have hge := names.split_fresh_ge_bound x j
        have hlt := names.lt_bound x
        omega
      · have heq : z.val=x := names.injective hc
        exact z.property heq
    · have hlt := names.lt_bound y.val
      change names.bound≤names.name y.val at hb
      omega

theorem NormalizedThirdSuccessor.stableNameMove
    (root : Fin m) (hk : 0<k) (hcycle : P.IsPathCycleConsistent) (D : ∀ x,Set (A x))
    (N : F.NormalizedThirdSuccessor root hk hcycle D)
    (G : ForkData N.normalized.system (fun y => w (ComponentCopy.parent (F.componentMinVariables root) y)))
    (names : FiniteVariableNames X)
    (hinj : ∀ j,Function.Injective (P.constraint j).scope) (hP : P.IsCrucial w D) :
    StableNameMove names (names.third (F.componentMinVariables root))
      (ComponentCopy.parent (F.componentMinVariables root)) F.IsStable G.IsStable
      N.normalized.system.Friends := by
  constructor
  · intro y hy hstable
    obtain ⟨z,rfl⟩ := (names.third_name_lt_old_bound_iff (F.componentMinVariables root) y).mp hy
    exact N.stable_old F root hk hcycle D G hinj hP z hstable
  · intro a b c ha hstable hb hc hbad
    obtain ⟨y,rfl⟩ := (names.third_name_lt_old_bound_iff (F.componentMinVariables root) a).mp ha
    rcases b with z | z
    · have hlt := names.lt_bound z
      change names.bound≤names.name z at hb
      omega
    · change (names.third (F.componentMinVariables root)).name c=names.name z.val at hc
      have hcold : (names.third (F.componentMinVariables root)).name c<names.bound :=
        hc ▸ names.lt_bound z.val
      obtain ⟨v,rfl⟩ := (names.third_name_lt_old_bound_iff (F.componentMinVariables root) c).mp hcold
      have hv : v=z.val := names.injective hc
      subst v
      exact F.third_stable_not_friend_child_and_parent root hk hcycle N.identity_cover y hstable z hbad

end ImpDichotomy.CSP.Heterogeneous.ForkData
