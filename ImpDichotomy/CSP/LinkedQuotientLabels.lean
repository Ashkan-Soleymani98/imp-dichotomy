import ImpDichotomy.CSP.NativeLinkedCongruences
import ImpDichotomy.Algebra.CongruenceRelationTransport

/-! # Actual quotient labels along native linked paths

This is the initial class propagation in Zhuk Theorem 9.4. A congruence
containing the actual linked congruence at the root yields an onto
quotient-label homomorphism at every reachable variable. The label fibers
are exactly the values linked to the chosen root congruence class.
-/

namespace ImpDichotomy.CSP.Heterogeneous

open Algebra

variable {X : Type} {A : X → Type} {m r : ℕ} {P : System X A m}
    {w : ∀ x, (Fin r → A x) → A x}

theorem System.linkedPairs_subdirect_of_path (hcycle : P.IsPathCycleConsistent)
    {x y : X} (path : ConstraintPath P x y) : IsSubdirect (P.LinkedPairs x y) := by
  constructor
  · intro a
    obtain ⟨b, hab, _⟩ := hcycle x a (path.append path.reverse)
    exact ⟨b, path, hab⟩
  · intro b
    obtain ⟨a, _, hab⟩ := hcycle y b (path.reverse.append path)
    exact ⟨a, path, hab⟩

theorem System.linkedPairs_leftFork_le
    {x y : X} (c : OperationCongruence (w x))
    (hc : ∀ a a', (a,a') ∈ P.LinkedPairs x x → c.setoid.r a a') :
    ∀ a a' b, (a,b) ∈ P.LinkedPairs x y → (a',b) ∈ P.LinkedPairs x y → c.setoid.r a a' := by
  intro a a' b hab ha'b
  exact hc a a' (P.linkedPairs_trans hab (P.linkedPairs_symm ha'b))

noncomputable def System.linkedQuotientLabelHom
    (hP : P.PreservedBy w) (hr : 0 < r) (hcycle : P.IsPathCycleConsistent)
    {x y : X} [Finite (A x)] [Finite (A y)]
    (path : ConstraintPath P x y) (c : OperationCongruence (w x))
    (hc : ∀ a a', (a,a') ∈ P.LinkedPairs x x → c.setoid.r a a') :
    OperationHom (w y) c.quotientOperation :=
  quotientLabelHom (P.linkedPairs_compatible hP hr hcycle)
    (P.linkedPairs_subdirect_of_path hcycle path) c (P.linkedPairs_leftFork_le c hc)

theorem System.linkedQuotientLabelHom_surjective
    (hP : P.PreservedBy w) (hr : 0 < r) (hcycle : P.IsPathCycleConsistent)
    {x y : X} [Finite (A x)] [Finite (A y)]
    (path : ConstraintPath P x y) (c : OperationCongruence (w x))
    (hc : ∀ a a', (a,a') ∈ P.LinkedPairs x x → c.setoid.r a a') :
    Function.Surjective (P.linkedQuotientLabelHom hP hr hcycle path c hc) :=
  quotientLabelHom_surjective _ _ _ _

theorem System.linkedQuotientLabelHom_eq_of_linked
    (hP : P.PreservedBy w) (hr : 0 < r) (hcycle : P.IsPathCycleConsistent)
    {x y : X} [Finite (A x)] [Finite (A y)]
    (path : ConstraintPath P x y) (c : OperationCongruence (w x))
    (hc : ∀ a a', (a,a') ∈ P.LinkedPairs x x → c.setoid.r a a')
    {a : A x} {b : A y} (hab : (a,b) ∈ P.LinkedPairs x y) :
    P.linkedQuotientLabelHom hP hr hcycle path c hc b = c.quotientHom a :=
  quotientLabelHom_eq_of_mem _ _ _ _ hab

theorem System.linkedQuotientLabelHom_fiber_iff
    (hP : P.PreservedBy w) (hr : 0 < r) (hcycle : P.IsPathCycleConsistent)
    {x y : X} [Finite (A x)] [Finite (A y)]
    (path : ConstraintPath P x y) (c : OperationCongruence (w x))
    (hc : ∀ a a', (a,a') ∈ P.LinkedPairs x x → c.setoid.r a a') (a : A x) (b : A y) :
    P.linkedQuotientLabelHom hP hr hcycle path c hc b = c.quotientHom a ↔
      ∃ a', c.setoid.r a a' ∧ (a',b) ∈ P.LinkedPairs x y :=
  quotientLabelHom_fiber_iff _ _ _ _ a b

theorem System.linkedQuotientLabelHom_coherent
    (hP : P.PreservedBy w) (hr : 0 < r) (hcycle : P.IsPathCycleConsistent)
    {x y z : X} [Finite (A x)] [Finite (A y)] [Finite (A z)]
    (py : ConstraintPath P x y) (pz : ConstraintPath P x z) (c : OperationCongruence (w x))
    (hc : ∀ a a', (a,a') ∈ P.LinkedPairs x x → c.setoid.r a a')
    {b : A y} {d : A z} (hbd : (b,d) ∈ P.LinkedPairs y z) :
    P.linkedQuotientLabelHom hP hr hcycle py c hc b =
      P.linkedQuotientLabelHom hP hr hcycle pz c hc d := by
  obtain ⟨a, hab⟩ := (P.linkedPairs_subdirect_of_path hcycle py).2 b
  rw [P.linkedQuotientLabelHom_eq_of_linked hP hr hcycle py c hc hab,
    P.linkedQuotientLabelHom_eq_of_linked hP hr hcycle pz c hc (P.linkedPairs_trans hab hbd)]

end ImpDichotomy.CSP.Heterogeneous
