import ImpDichotomy.CSP.NativeParallelogramMixedSystems
import ImpDichotomy.CSP.NativeExpandedCoverStrategies

/-! # Actual initial copied strategies for both source-9.9 systems -/

namespace ImpDichotomy.CSP.Heterogeneous.NativeParallelogram

variable {X : Type} {A : X → Type} {m l : ℕ} [DecidableEq X]

theorem parent_surjective (free : Finset X) : Function.Surjective (parent free) := by
  intro x
  by_cases hx : x∈free
  · exact ⟨.inl ⟨x,hx⟩,rfl⟩
  · exact ⟨.inr (.inr (0,⟨x,hx⟩)),rfl⟩

theorem whole_scope_injective (U : System X A m) (V : System X A l)
    (hU : ∀ j,Function.Injective (U.constraint j).scope)
    (hV : ∀ j,Function.Injective (V.constraint j).scope) :
    ∀ j,Function.Injective ((whole U V).constraint j).scope := by
  intro j
  refine Fin.addCases (motive := fun t => Function.Injective ((whole U V).constraint t).scope)
    (fun q => ?_) (fun q => ?_) j
  · exact Eq.mp (congrArg (fun c : Constraint X A => Function.Injective c.scope)
      (Fin.addCases_left (motive := fun _ : Fin (m+l) => Constraint X A)
        (left := U.constraint) (right := V.constraint) q).symm) (hU q)
  · exact Eq.mp (congrArg (fun c : Constraint X A => Function.Injective c.scope)
      (Fin.addCases_right (motive := fun _ : Fin (m+l) => Constraint X A)
        (left := U.constraint) (right := V.constraint) q).symm) (hV q)

theorem replacement_covering (U : System X A m) (V : System X A l) (free : Finset X)
    (S : Set free) [DecidablePred (fun i => i∈S)]
    (hinjU : ∀ j,Function.Injective (U.constraint j).scope)
    (hinjV : ∀ j,Function.Injective (V.constraint j).scope) :
    ExpandedCovering (whole U V) (parent free) (replacement U V free S) := by
  have renamed (c : Constraint X A) (j : Fin (m+l)) (hj : (whole U V).constraint j=c)
      (hinj : Function.Injective c.scope) (f : X → Variable free) (hf : ∀ x,parent free (f x)=x) :
      let d := c.renameVariables (parent free) f hf
      Function.Injective (d.pushForward (parent free)).scope ∧
        ∃ q,(d.pushForward (parent free)).WeakerOrEquivalent ((whole U V).constraint q) := by
    refine ⟨?_,j,?_⟩
    · rw [Constraint.renamed_parent_scope_eq]
      exact hinj
    · rw [hj]
      exact c.renamed_parent_weakerEquivalent _ _ _
  have all (c : Constraint (Variable free) (fun z => A (parent free z)))
      (hc : c∈constraints U V free S) :
      Function.Injective (c.pushForward (parent free)).scope ∧
        ∃ q,(c.pushForward (parent free)).WeakerOrEquivalent ((whole U V).constraint q) := by
    rcases List.mem_append.mp hc with hc | hc
    · obtain ⟨cs,hcs,hc⟩ := List.mem_flatten.mp hc
      obtain ⟨r,rfl⟩ := List.mem_ofFn.mp hcs
      obtain ⟨j,rfl⟩ := List.mem_ofFn.mp hc
      exact renamed (U.constraint j) (j.castAdd l)
        (Fin.addCases_left (motive := fun _ : Fin (m+l) => Constraint X A)
          (left := U.constraint) (right := V.constraint) j) (hinjU j)
        (copyName free S r) (parent_copyName free S r)
    · obtain ⟨j,rfl⟩ := List.mem_ofFn.mp hc
      exact renamed (V.constraint j) (j.natAdd m)
        (Fin.addCases_right (motive := fun _ : Fin (m+l) => Constraint X A)
          (left := U.constraint) (right := V.constraint) j) (hinjV j)
        (backgroundName free) (parent_backgroundName free)
  exact ⟨fun t => Or.inl (all _ (List.get_mem (constraints U V free S) t))⟩

end ImpDichotomy.CSP.Heterogeneous.NativeParallelogram

namespace ImpDichotomy.CSP.ScopedInstance.ReductionStrategy

open Heterogeneous Heterogeneous.NativeParallelogram

variable {X D : Type} [Fintype X] [DecidableEq X] [Fintype D] [DecidableEq D]
    {r m l : ℕ} {w : (Fin r → D) → D} {A : X → Finset D}

def parallelogramReplacementStrategy
    (U : System X (fun x => (A x : Set D)) m) (V : System X (fun x => (A x : Set D)) l)
    (free : Finset X) (partition : Set free) [DecidablePred (fun i => i∈partition)]
    (hinjU : ∀ j,Function.Injective (U.constraint j).scope)
    (hinjV : ∀ j,Function.Injective (V.constraint j).scope)
    (S : ReductionStrategy (whole U V).toScoped w) :
    ReductionStrategy (replacement U V free partition).toScoped w :=
  S.nativeCoverStrategy (parent free) (replacement U V free partition)
    (replacement_covering U V free partition hinjU hinjV) (whole_scope_injective U V hinjU hinjV)
    (parent_surjective free)

def parallelogramMixedStrategy
    (U : System X (fun x => (A x : Set D)) m) (V : System X (fun x => (A x : Set D)) l)
    (free : Finset X) (partition : Set free) [DecidablePred (fun i => i∈partition)]
    (hinjU : ∀ j,Function.Injective (U.constraint j).scope)
    (hinjV : ∀ j,Function.Injective (V.constraint j).scope)
    (S : ReductionStrategy (whole U V).toScoped w) :
    ReductionStrategy (mixedSystem U V free partition).toScoped w :=
  S.nativeCoverStrategy (mixedParent free) (mixedSystem U V free partition)
    (mixed_covering U V free partition hinjU hinjV) (whole_scope_injective U V hinjU hinjV)
    (mixedParent_surjective free)

theorem parallelogramReplacementStrategy_minimal
    (U : System X (fun x => (A x : Set D)) m) (V : System X (fun x => (A x : Set D)) l)
    (free : Finset X) (partition : Set free) [DecidablePred (fun i => i∈partition)]
    (hinjU : ∀ j,Function.Injective (U.constraint j).scope)
    (hinjV : ∀ j,Function.Injective (V.constraint j).scope)
    (S : ReductionStrategy (whole U V).toScoped w) (hS : S.IsMinimal) :
    (parallelogramReplacementStrategy U V free partition hinjU hinjV S).IsMinimal :=
  S.nativeCoverStrategy_minimal hS _ _ _ _ _

theorem parallelogramMixedStrategy_minimal
    (U : System X (fun x => (A x : Set D)) m) (V : System X (fun x => (A x : Set D)) l)
    (free : Finset X) (partition : Set free) [DecidablePred (fun i => i∈partition)]
    (hinjU : ∀ j,Function.Injective (U.constraint j).scope)
    (hinjV : ∀ j,Function.Injective (V.constraint j).scope)
    (S : ReductionStrategy (whole U V).toScoped w) (hS : S.IsMinimal) :
    (parallelogramMixedStrategy U V free partition hinjU hinjV S).IsMinimal :=
  S.nativeCoverStrategy_minimal hS _ _ _ _ _

end ImpDichotomy.CSP.ScopedInstance.ReductionStrategy
