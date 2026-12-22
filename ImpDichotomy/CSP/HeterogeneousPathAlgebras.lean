import ImpDichotomy.CSP.PrimeReplacementAlgebras
import ImpDichotomy.CSP.HeterogeneousPaths

/-!
# Compatibility of actual native paths and linked-pair relations

Path witnesses include coherence at repeated variables. That condition is
preserved coordinatewise, so the construction applies without an injective
scope assumption. Finite cycle consistency then gives a common actual path
for every input row in a linked-pair relation.
-/

namespace ImpDichotomy.CSP.Heterogeneous

open Algebra

variable {X : Type} {A : X → Type} {m r : ℕ}

theorem castValue_basicOperation (w : ∀ x, (Fin r → A x) → A x) {x y : X}
    (h : x = y) (a : Fin r → A x) :
    castValue h (w x a) = w y (fun q => castValue h (a q)) := by
  cases h
  rfl

theorem Constraint.CoherentTuple.operation (c : Constraint X A)
    (w : ∀ x, (Fin r → A x) → A x)
    {a : Fin r → ∀ i, A (c.scope i)} (ha : ∀ q, c.CoherentTuple (a q)) :
    c.CoherentTuple (Relations.productOperation (fun i => w (c.scope i)) a) := by
  intro i i' h
  change castValue h (w (c.scope i) (fun q => a q i)) = w (c.scope i') (fun q => a q i')
  rw [castValue_basicOperation]
  exact congrArg (w (c.scope i')) (funext fun q => ha q i i' h)

theorem ConstraintPath.compatible {P : System X A m}
    {w : ∀ x, (Fin r → A x) → A x} (hP : P.PreservedBy w)
    {x y : X} (path : ConstraintPath P x y) : CompatibleRelation (w x) (w y) path.relation := by
  induction path with
  | nil x =>
      intro a b hab
      exact congrArg (w x) (funext hab)
  | transport h =>
      intro a b hab
      change castValue h (w _ a) = w _ b
      rw [castValue_basicOperation]
      exact congrArg (w _) (funext hab)
  | step j i i' =>
      intro a b hab
      choose t ht hcoh ha hb using hab
      refine ⟨Relations.productOperation (fun q => w ((P.constraint j).scope q)) t,
        hP j t ht, Constraint.CoherentTuple.operation (P.constraint j) w hcoh, ?_, ?_⟩
      · exact congrArg (w _) (funext ha)
      · exact congrArg (w _) (funext hb)
  | append p q ihp ihq =>
      intro a c hac
      choose b hab hbc using hac
      exact ⟨w _ b, ihp a b hab, ihq b c hbc⟩

theorem System.linkedPairs_compatible {P : System X A m}
    {w : ∀ x, (Fin r → A x) → A x} (hP : P.PreservedBy w) (hr : 0 < r)
    (hcycle : P.IsPathCycleConsistent) {x y : X} [Finite (A x)] [Finite (A y)] :
    CompatibleRelation (w x) (w y) (P.LinkedPairs x y) := by
  intro a b hab
  obtain ⟨path, _⟩ := hab ⟨0, hr⟩
  obtain ⟨common, hcommon⟩ := ConstraintPath.exists_path_defining_linked hcycle path
  rw [← hcommon] at hab ⊢
  exact common.compatible hP a b hab

end ImpDichotomy.CSP.Heterogeneous
