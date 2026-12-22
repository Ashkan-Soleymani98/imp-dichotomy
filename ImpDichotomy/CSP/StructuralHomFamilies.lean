import ImpDichotomy.CSP.HomStructuralFamilies
import ImpDichotomy.CSP.StructuralTransport

/-! # Four-type families pulled back through actual homomorphisms -/

namespace ImpDichotomy.CSP.AlgebraicReductions

open Algebra ScopedInstance

variable {D I : Type} {A : I → Type} {r : ℕ}

theorem linear_hom_family_preimage [Finite D] [∀ i, Finite (A i)]
    {w : (Fin r → D) → D} (hr : 2 ≤ r)
    (v : ∀ i, (Fin r → A i) → A i) (f : ∀ i, OperationHom w (v i))
    (C : ∀ i, Set (A i)) (hC : ∀ i, IsLinearSubuniverse (v i) (C i)) :
    IsLinearSubuniverse w {d | ∀ i, f i d ∈ C i} := by
  have hpre (i : I) := (hC i).preimage (f i) hr
  constructor
  · intro args hargs i
    exact (hpre i).1 args (fun j => hargs j i)
  · intro a ha b hab i
    exact (hpre i).2 a (ha i) b hab

def UniformStructuralFamily (kind : ReductionKind)
    (v : ∀ i, (Fin r → A i) → A i) (C : ∀ i, Set (A i)) : Prop :=
  match kind with
  | .absorbing => (∀ i, IsSubuniverse (v i) (C i)) ∧
      ∃ term : AlgebraTerm r (Fin 2), ∀ i, AbsorbsWith (v i) Set.univ (C i) term
  | .central => ∀ i, IsCenter (v i) (C i)
  | .pc => ∀ i, IsPCSubuniverse (v i) (C i)
  | .linear => ∀ i, IsLinearSubuniverse (v i) (C i)

theorem UniformStructuralFamily.reindex {J : Type} {kind : ReductionKind}
    {v : ∀ i, (Fin r → A i) → A i} {C : ∀ i, Set (A i)}
    (hC : UniformStructuralFamily kind v C) (e : J → I) :
    UniformStructuralFamily kind (fun j => v (e j)) (fun j => C (e j)) := by
  cases kind with
  | absorbing =>
      obtain ⟨hclosed, term, hterm⟩ := hC
      exact ⟨fun j => hclosed (e j), term, fun j => hterm (e j)⟩
  | central => exact fun j => hC (e j)
  | pc => exact fun j => hC (e j)
  | linear => exact fun j => hC (e j)

theorem UniformStructuralFamily.coordinate
    {kind : ReductionKind} {v : ∀ i, (Fin r → A i) → A i} {C : ∀ i, Set (A i)}
    (hC : UniformStructuralFamily kind v C) (i : I) : HasStructuralType kind (v i) (C i) := by
  cases kind with
  | absorbing =>
      obtain ⟨hclosed, term, hterm⟩ := hC
      exact ⟨Set.subset_univ _, isSubuniverse_univ _, hclosed i, term, hterm i⟩
  | central => exact hC i
  | pc => exact hC i
  | linear => exact hC i

theorem UniformStructuralFamily.preimage_of_nonempty [Fintype I]
    [Finite D] [∀ i, Finite (A i)]
    {kind : ReductionKind} {w : (Fin r → D) → D} (hw : IsSpecialWeakNearUnanimity w) (hr : 2 ≤ r)
    (v : ∀ i, (Fin r → A i) → A i) (f : ∀ i, OperationHom w (v i))
    (hsurj : ∀ i, Function.Surjective (f i)) (C : ∀ i, Set (A i))
    (hC : UniformStructuralFamily kind v C) (hne : ∃ d, ∀ i, f i d ∈ C i) :
    HasStructuralType kind w {d | ∀ i, f i d ∈ C i} := by
  cases kind with
  | absorbing =>
      obtain ⟨hclosed, term, hterm⟩ := hC
      exact binary_hom_family_preimage v f C hclosed term hterm
  | central => exact center_hom_family_preimage_of_nonempty hw v f hsurj C hC hne
  | pc => exact pc_hom_family_preimage hw v f hsurj C hC
  | linear => exact linear_hom_family_preimage hr v f C hC

end ImpDichotomy.CSP.AlgebraicReductions
