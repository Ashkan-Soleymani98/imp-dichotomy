import ImpDichotomy.CSP.RelationStructuralRestrictions

/-!
# Structural families pulled back through actual algebra homomorphisms

This form of the relation-restriction construction applies directly to
partially restricted solution algebras. It needs maps only for the
constrained coordinates, so unrelated existential projections need not be
surjective.
-/

namespace ImpDichotomy.CSP.AlgebraicReductions

open Algebra ScopedInstance

variable {D I : Type} {A : I → Type} {r : ℕ}

theorem center_hom_family_preimage_of_nonempty [Fintype I]
    {w : (Fin r → D) → D} (hw : IsSpecialWeakNearUnanimity w)
    (v : ∀ i, (Fin r → A i) → A i) (f : ∀ i, OperationHom w (v i))
    (hsurj : ∀ i, Function.Surjective (f i)) (C : ∀ i, Set (A i))
    (hC : ∀ i, IsCenter (v i) (C i)) (hne : ∃ d, ∀ i, f i d ∈ C i) :
    IsCenter w {d | ∀ i, f i d ∈ C i} := by
  classical
  obtain ⟨d, hd⟩ := hne
  letI : Nonempty D := ⟨d⟩
  have hpre (i : I) : IsCenter w ((f i) ⁻¹' C i) := (hC i).preimage (f i) (hsurj i) hw
  have hne' : (⋂ i, (f i) ⁻¹' C i).Nonempty := ⟨d, Set.mem_iInter.mpr hd⟩
  simpa only [Set.preimage, Set.iInter_setOf] using
    IsCenter.finite_intersection hw (fun i => (f i) ⁻¹' C i) hpre hne'

theorem pc_hom_family_preimage [Fintype I]
    {w : (Fin r → D) → D} (hw : IsSpecialWeakNearUnanimity w)
    (v : ∀ i, (Fin r → A i) → A i) (f : ∀ i, OperationHom w (v i))
    (hsurj : ∀ i, Function.Surjective (f i)) (C : ∀ i, Set (A i))
    (hC : ∀ i, IsPCSubuniverse (v i) (C i)) :
    IsPCSubuniverse w {d | ∀ i, f i d ∈ C i} := by
  apply IsPCSubuniverse.finite_intersection
  intro i
  exact IsPCSubuniverse.preimage_of_surjective (f i) (hsurj i) hw (hC i)

theorem binary_hom_family_preimage
    {w : (Fin r → D) → D}
    (v : ∀ i, (Fin r → A i) → A i) (f : ∀ i, OperationHom w (v i))
    (C : ∀ i, Set (A i)) (hC : ∀ i, IsSubuniverse (v i) (C i))
    (term : AlgebraTerm r (Fin 2))
    (hterm : ∀ i, AbsorbsWith (v i) Set.univ (C i) term) :
    BinaryAbsorbs w Set.univ {d | ∀ i, f i d ∈ C i} := by
  refine ⟨Set.subset_univ _, isSubuniverse_univ _, ?_, term, ?_⟩
  · intro a ha i
    rw [(f i).map_operation]
    exact hC i _ (fun j => ha j i)
  · intro a _ j hj i
    rw [(f i).map_term]
    exact hterm i _ (fun _ => Set.mem_univ _) j (fun q hq => hj q hq i)

def UniformNonlinearFamily (kind : ReductionKind)
    (v : ∀ i, (Fin r → A i) → A i) (C : ∀ i, Set (A i)) : Prop :=
  match kind with
  | .absorbing => (∀ i, IsSubuniverse (v i) (C i)) ∧
      ∃ term : AlgebraTerm r (Fin 2), ∀ i, AbsorbsWith (v i) Set.univ (C i) term
  | .central => ∀ i, IsCenter (v i) (C i)
  | .pc => ∀ i, IsPCSubuniverse (v i) (C i)
  | .linear => False

theorem UniformNonlinearFamily.reindex {J : Type} {kind : ReductionKind}
    {v : ∀ i, (Fin r → A i) → A i} {C : ∀ i, Set (A i)}
    (hC : UniformNonlinearFamily kind v C) (e : J → I) :
    UniformNonlinearFamily kind (fun j => v (e j)) (fun j => C (e j)) := by
  cases kind with
  | absorbing =>
      obtain ⟨hclosed, term, hterm⟩ := hC
      exact ⟨fun j => hclosed (e j), term, fun j => hterm (e j)⟩
  | central => exact fun j => hC (e j)
  | pc => exact fun j => hC (e j)
  | linear => exact hC.elim

theorem UniformNonlinearFamily.preimage_of_nonempty [Fintype I]
    {kind : ReductionKind} {w : (Fin r → D) → D} (hw : IsSpecialWeakNearUnanimity w)
    (v : ∀ i, (Fin r → A i) → A i) (f : ∀ i, OperationHom w (v i))
    (hsurj : ∀ i, Function.Surjective (f i)) (C : ∀ i, Set (A i))
    (hC : UniformNonlinearFamily kind v C) (hne : ∃ d, ∀ i, f i d ∈ C i) :
    HasNonlinearType kind w {d | ∀ i, f i d ∈ C i} := by
  cases kind with
  | absorbing =>
      obtain ⟨hclosed, term, hterm⟩ := hC
      exact binary_hom_family_preimage v f C hclosed term hterm
  | central => exact center_hom_family_preimage_of_nonempty hw v f hsurj C hC hne
  | pc => exact pc_hom_family_preimage hw v f hsurj C hC
  | linear => exact hC.elim

end ImpDichotomy.CSP.AlgebraicReductions
