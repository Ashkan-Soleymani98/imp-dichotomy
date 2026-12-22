import ImpDichotomy.CSP.LinkedComponentPrimeExtensions
import ImpDichotomy.CSP.LinkedNonlinearCruciality

/-!
# The absorbing/central final contradiction from an actual component

The whole crucial system need not be connected or linked. An actual
nonempty constraint selection which is linked and connected supplies the
prime bridge in one of its literal parent constraints, as in Zhuk 9.7.
-/

namespace ImpDichotomy.CSP.Heterogeneous

open Algebra AlgebraicReductions ScopedInstance

variable {X : Type} [Fintype X] {A : X → Type} [∀ x, Fintype (A x)] {m l r : ℕ}
    {P : System X A m} [∀ j, DecidableEq (P.constraint j).Index]
    {w : ∀ x, (Fin r → A x) → A x}

theorem System.IsCrucial.false_of_linked_component_absorbing_or_central
    {D : ∀ x, Set (A x)} (hcr : P.IsCrucial w D) (hD : ∀ x, (D x).Nonempty)
    (hP : ∀ j, (P.constraint j).Compatible w)
    (hinj : ∀ j, Function.Injective (P.constraint j).scope)
    (hw : ∀ x, IsSpecialWeakNearUnanimity (w x)) (hr : 2 ≤ r)
    (hcycle : P.IsPathCycleConsistent)
    (indices : Fin l → Fin m) (hl : 0 < l) (F : ForkData (P.selectConstraints indices) w)
    (hconnected : F.IsConnected) (hlinked : (P.selectConstraints indices).IsLinked)
    (hsat : P.Solutions.Nonempty)
    {kind : ReductionKind} (hkind : kind = .absorbing ∨ kind = .central)
    (hfamily : UniformStructuralFamily kind w D) : False := by
  classical
  let j : Fin l := ⟨0, hl⟩
  obtain ⟨a, ha⟩ := hsat
  have hindex : Nonempty (P.constraint (indices j)).Index :=
    (P.constraint (indices j)).index_nonempty_of_relation_nonempty_proper
      ⟨_, ha (indices j)⟩ (F.critical j).meet_irreducible.proper
  let i := Classical.choice hindex
  obtain ⟨p, hp, hid, ζ, hζ, hstrict, hzero⟩ :=
    F.exists_parent_prime_extension_of_linked_selection indices hcycle hconnected hlinked j i
      (hw ((P.constraint (indices j)).scope i)) hr
  exact (hcr.constraint (indices j)).false_of_absorbing_or_central_primeReplacement hD hP
    (hinj (indices j)) hw hr hp hid hζ hstrict hzero ⟨a, ha⟩ hkind hfamily

end ImpDichotomy.CSP.Heterogeneous
