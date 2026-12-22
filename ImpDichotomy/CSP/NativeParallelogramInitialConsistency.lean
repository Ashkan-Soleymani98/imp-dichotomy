import ImpDichotomy.CSP.NativeParallelogramCoverings
import ImpDichotomy.CSP.NativeCoverIrreducibility

/-! # Actual initial consistency and injective scopes of the two copies

The only initial cycle/irreducibility premises concern the original whole
instance. Its literal expanded covers give both the replacement and mixed
systems, including their actual finite numberings.
-/

namespace ImpDichotomy.CSP.Heterogeneous

variable {X Y : Type} {A : X → Type}

theorem Constraint.renamed_scope_injective (c : Constraint X A) (p : Y → X) (f : X → Y)
    (hf : ∀ x,p (f x)=x) (hc : Function.Injective c.scope) :
    Function.Injective (c.renameVariables p f hf).scope :=
  (Function.LeftInverse.injective hf).comp hc

end ImpDichotomy.CSP.Heterogeneous

namespace ImpDichotomy.CSP.Heterogeneous.NativeParallelogram

variable {X : Type} {A : X → Type} [DecidableEq X] {m l : ℕ}

theorem replacement_scope_injective (U : System X A m) (V : System X A l) (free : Finset X)
    (corners : Set free) [DecidablePred (fun i => i∈corners)]
    (hU : ∀ j,Function.Injective (U.constraint j).scope)
    (hV : ∀ j,Function.Injective (V.constraint j).scope) :
    ∀ j,Function.Injective ((replacement U V free corners).constraint j).scope := by
  have all (c) (hc : c∈constraints U V free corners) : Function.Injective c.scope := by
    rcases List.mem_append.mp hc with hc | hc
    · obtain ⟨cs,hcs,hc⟩ := List.mem_flatten.mp hc
      obtain ⟨r,rfl⟩ := List.mem_ofFn.mp hcs
      obtain ⟨j,rfl⟩ := List.mem_ofFn.mp hc
      exact (U.constraint j).renamed_scope_injective _ _ _ (hU j)
    · obtain ⟨j,rfl⟩ := List.mem_ofFn.mp hc
      exact (V.constraint j).renamed_scope_injective _ _ _ (hV j)
  exact fun j => all _ (List.get_mem (constraints U V free corners) j)

theorem mixed_scope_injective (U : System X A m) (V : System X A l) (free : Finset X)
    (corners : Set free) [DecidablePred (fun i => i∈corners)]
    (hU : ∀ j,Function.Injective (U.constraint j).scope)
    (hV : ∀ j,Function.Injective (V.constraint j).scope) :
    ∀ j,Function.Injective ((mixedSystem U V free corners).constraint j).scope := by
  have all (c) (hc : c∈mixedConstraints U V free corners) : Function.Injective c.scope := by
    rcases List.mem_append.mp hc with hc | hc
    · rcases List.mem_append.mp hc with hc | hc
      · obtain ⟨j,rfl⟩ := List.mem_ofFn.mp hc
        exact (U.constraint j).renamed_scope_injective _ _ _ (hU j)
      · obtain ⟨cs,hcs,hc⟩ := List.mem_flatten.mp hc
        obtain ⟨r,rfl⟩ := List.mem_ofFn.mp hcs
        obtain ⟨j,rfl⟩ := List.mem_ofFn.mp hc
        exact (U.constraint j).renamed_scope_injective _ _ _ (hU j)
    · obtain ⟨j,rfl⟩ := List.mem_ofFn.mp hc
      exact (V.constraint j).renamed_scope_injective _ _ _ (hV j)
  exact fun j => all _ (List.get_mem (mixedConstraints U V free corners) j)

end ImpDichotomy.CSP.Heterogeneous.NativeParallelogram

namespace ImpDichotomy.CSP.Heterogeneous.NativeParallelogram

open Algebra ScopedInstance

variable {X D : Type} [Fintype X] [DecidableEq X] [Fintype D] [DecidableEq D]
    {r m l N : ℕ} {w : (Fin r → D) → D}

theorem replacement_initial_numbered_consistency
    (B : ClosedDomains (X := X) w)
    (U : System X (fun x => (B.domains x : Set D)) m)
    (V : System X (fun x => (B.domains x : Set D)) l)
    (S : ReductionStrategy (whole U V).toScoped w)
    (hU : ∀ j,Function.Injective (U.constraint j).scope)
    (hV : ∀ j,Function.Injective (V.constraint j).scope)
    (hcycle : (whole U V).IsPathCycleConsistent) (hirr : (whole U V).toScoped.IsIrreducible)
    (free : Finset X) (corners : Set free) [DecidablePred (fun i => i∈corners)]
    (e : Variable free≃Fin N) :
    ((replacement U V free corners).renameVariables e).toScoped.IsCycleConsistent ∧
      ((replacement U V free corners).renameVariables e).toScoped.IsIrreducible :=
  (whole U V).nativeCover_numbered_consistency B S (whole_scope_injective U V hU hV)
    hcycle hirr (parent free) (replacement U V free corners)
    (replacement_covering U V free corners hU hV) e

theorem mixed_initial_numbered_consistency
    (B : ClosedDomains (X := X) w)
    (U : System X (fun x => (B.domains x : Set D)) m)
    (V : System X (fun x => (B.domains x : Set D)) l)
    (S : ReductionStrategy (whole U V).toScoped w)
    (hU : ∀ j,Function.Injective (U.constraint j).scope)
    (hV : ∀ j,Function.Injective (V.constraint j).scope)
    (hcycle : (whole U V).IsPathCycleConsistent) (hirr : (whole U V).toScoped.IsIrreducible)
    (free : Finset X) (corners : Set free) [DecidablePred (fun i => i∈corners)]
    (e : MixedVariable free≃Fin N) :
    ((mixedSystem U V free corners).renameVariables e).toScoped.IsCycleConsistent ∧
      ((mixedSystem U V free corners).renameVariables e).toScoped.IsIrreducible :=
  (whole U V).nativeCover_numbered_consistency B S (whole_scope_injective U V hU hV)
    hcycle hirr (mixedParent free) (mixedSystem U V free corners)
    (mixed_covering U V free corners hU hV) e

end ImpDichotomy.CSP.Heterogeneous.NativeParallelogram
