import ImpDichotomy.CSP.BridgeSingletonAbsorption
import ImpDichotomy.CSP.CenterAbsorption
import ImpDichotomy.CSP.CenterFreeRelations

/-!
# The algebra in the minimal-carrier bridge case

In the concrete case where every proper subuniverse has at most one
element, a full-diagonal normalized bridge makes the algebra simple and
excludes every proper binary absorber and center.  Simplicity follows
from actual congruence classes; the exclusion of centers uses their proved
absorbing terms.  These are derived local base-case properties for Zhuk
Theorem 8.17, not extra classifier or solver principles.
-/

namespace ImpDichotomy.CSP.Relations

open Algebra AlgebraicReductions

variable {D : Type} {k : ℕ}

def SmallProperSubuniverses (w : (Fin k → D) → D) : Prop :=
  ∀ S : Set D, IsSubuniverse w S → S ≠ Set.univ → S.Subsingleton

theorem SmallProperSubuniverses.isSimple {w : (Fin k → D) → D}
    (hsmall : SmallProperSubuniverses w) (hid : IsIdempotent w) : IsSimple w := by
  intro c
  by_cases hfull : ∀ a b : D, c.setoid.r a b
  · exact Or.inr hfull
  · left
    intro a b
    constructor
    · intro hab
      let S : Set D := {x | c.setoid.r a x}
      have hS : IsSubuniverse w S := by
        intro v hv
        have h := c.compatible (fun _ => a) v hv
        simpa only [hid a] using h
      have hproper : S ≠ Set.univ := by
        intro heq
        apply hfull
        intro x y
        have hax : x ∈ S := heq.symm ▸ Set.mem_univ x
        have hay : y ∈ S := heq.symm ▸ Set.mem_univ y
        exact c.setoid.trans (c.setoid.symm hax) hay
      exact hsmall S hS hproper (c.setoid.refl a) hab
    · intro heq
      exact heq ▸ c.setoid.refl a

theorem SmallProperSubuniverses.noProperBinaryAbsorber
    {w : (Fin k → D) → D} (hsmall : SmallProperSubuniverses w) (hid : IsIdempotent w)
    {c : OperationCongruence w} {B : Set ((D × D) × (D × D))}
    (hB : IsBridge c c B) (hfull : bridgeDiagonal B = Set.univ) (hpair : PairReflexive B) :
    NoProperBinaryAbsorber w := by
  intro C hne habs
  by_contra hproper
  obtain ⟨z, hz⟩ := hne
  have hsingle : C = {z} := by
    apply Set.Subset.antisymm
    · intro x hx
      exact Set.mem_singleton_iff.mpr (hsmall C habs.closed hproper hx hz)
    · intro x hx
      exact Set.mem_singleton_iff.mp hx ▸ hz
  have h := habs.toAbsorbs
  rw [hsingle] at h
  exact no_singleton_absorber_of_full_bridge hid hB hfull hpair z h

theorem SmallProperSubuniverses.noProperCenter
    {w : (Fin k → D) → D} (hsmall : SmallProperSubuniverses w) (hid : IsIdempotent w)
    (hk : 2 ≤ k) {c : OperationCongruence w} {B : Set ((D × D) × (D × D))}
    (hB : IsBridge c c B) (hfull : bridgeDiagonal B = Set.univ) (hpair : PairReflexive B) :
    NoProperCenter w := by
  intro C hne hC
  by_contra hproper
  obtain ⟨z, hz⟩ := hne
  have hsingle : C = {z} := by
    apply Set.Subset.antisymm
    · intro x hx
      exact Set.mem_singleton_iff.mpr (hsmall C hC.closed hproper hx hz)
    · intro x hx
      exact Set.mem_singleton_iff.mp hx ▸ hz
  have habs := hC.absorbs hk
  rw [hsingle] at habs
  exact no_singleton_absorber_of_full_bridge hid hB hfull hpair z habs

end ImpDichotomy.CSP.Relations
