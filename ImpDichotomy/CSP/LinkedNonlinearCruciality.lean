import ImpDichotomy.CSP.NonlinearReplacementConsequences
import ImpDichotomy.CSP.ConnectedPrimeExtensions

/-!
# The linked connected absorbing/central case of Zhuk 9.7

The full bridge and strict prime extension are constructed from actual
linked paths and connectedness. Thus there is no prime-extension or
solution-projection premise in the resulting contradiction. The remaining
source induction must supply connectedness and rectangular critical tables.
-/

namespace ImpDichotomy.CSP.Heterogeneous

open Algebra AlgebraicReductions ScopedInstance

variable {X : Type} [Fintype X] {A : X → Type} [∀ x, Fintype (A x)] {m r : ℕ}
    {P : System X A m} [∀ j, DecidableEq (P.constraint j).Index]
    {w : ∀ x, (Fin r → A x) → A x}

theorem Constraint.index_nonempty_of_relation_nonempty_proper (c : Constraint X A)
    (hne : c.relation.Nonempty) (hproper : c.relation ≠ Set.univ) : Nonempty c.Index := by
  classical
  by_contra h
  haveI : IsEmpty c.Index := not_nonempty_iff.mp h
  obtain ⟨t, ht⟩ := hne
  apply hproper
  apply Set.eq_univ_of_forall
  intro a
  have heq : a = t := funext fun i => isEmptyElim i
  exact heq.symm ▸ ht

theorem ForkData.false_of_linked_connected_absorbing_or_central
    (F : ForkData P w) {D : ∀ x, Set (A x)} (hcr : P.IsCrucial w D)
    (hD : ∀ x, (D x).Nonempty)
    (hinj : ∀ j, Function.Injective (P.constraint j).scope)
    (hw : ∀ x, IsSpecialWeakNearUnanimity (w x)) (hr : 2 ≤ r)
    (hcycle : P.IsPathCycleConsistent) (hconnected : F.IsConnected) (hlinked : P.IsLinked)
    (hsat : P.Solutions.Nonempty)
    {kind : ReductionKind} (hkind : kind = .absorbing ∨ kind = .central)
    (hfamily : UniformStructuralFamily kind w D) : False := by
  classical
  let selected : Fin m := Classical.choice hcr.nonempty
  obtain ⟨a, ha⟩ := hsat
  have hindex : Nonempty (P.constraint selected).Index :=
    (P.constraint selected).index_nonempty_of_relation_nonempty_proper
      ⟨_, ha selected⟩ (F.critical selected).meet_irreducible.proper
  let i := Classical.choice hindex
  obtain ⟨p, hp, hid, ζ, hζ, hstrict, hzero⟩ :=
    F.exists_prime_constraint_extension_of_linked hcycle hconnected hlinked selected i
      (hw ((P.constraint selected).scope i)) hr
  exact (hcr.constraint selected).false_of_absorbing_or_central_primeReplacement hD
    (fun j => (F.critical j).meet_irreducible.closed) (hinj selected) hw hr hp hid
    hζ hstrict hzero ⟨a, ha⟩ hkind hfamily

end ImpDichotomy.CSP.Heterogeneous
