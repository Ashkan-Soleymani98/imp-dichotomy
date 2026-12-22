import ImpDichotomy.CSP.ReflexiveNonlinearLinks
import ImpDichotomy.CSP.InternalDomainProducts
import ImpDichotomy.CSP.CrucialInstances

/-!
# Source 8.7 on an actual finite heterogeneous solution system

Two endpoint names have the same actual carrier; all remaining variables
retain their individual carriers, operations, and reduced domains.  The
internal block is the actual product of those domains.  Actual reduced
diagonal solutions and one ambient solution produce three actual reduced
solutions forming the required endpoint path.  No table or solution
closure premise is left after actual polymorphism preservation.
-/

namespace ImpDichotomy.CSP.Heterogeneous.GroupedEndpoints

open Algebra AlgebraicReductions Relations

variable {Y D : Type} {A : Y → Type} {m k : ℕ}

abbrev Variable (Y : Type) := Bool ⊕ Y

def Carrier (D : Type) (A : Y → Type) : Variable Y → Type
  | .inl _ => D
  | .inr y => A y

def operations (w : (Fin k → D) → D) (v : ∀ y, (Fin k → A y) → A y) :
    ∀ z, (Fin k → Carrier D A z) → Carrier D A z
  | .inl _ => w
  | .inr y => v y

def assemble (a b : D) (t : ∀ y, A y) : ∀ z : Variable Y, Carrier D A z
  | .inl false => a
  | .inl true => b
  | .inr y => t y

def domains (B : Set D) (C : ∀ y, Set (A y)) : ∀ z : Variable Y, Set (Carrier D A z)
  | .inl _ => B
  | .inr y => C y

def relation (P : System (Variable Y) (Carrier D A) m) (a b : D) (t : ∀ y, A y) : Prop :=
  assemble a b t ∈ P.Solutions

theorem assemble_eta (s : ∀ z : Variable Y, Carrier D A z) :
    assemble (s (.inl false)) (s (.inl true)) (fun y => s (.inr y)) = s := by
  funext z
  cases z with
  | inl b => cases b <;> rfl
  | inr y => rfl

theorem relation_closed (P : System (Variable Y) (Carrier D A) m)
    (w : (Fin k → D) → D) (v : ∀ y, (Fin k → A y) → A y)
    (hP : ∀ j, (P.constraint j).PreservedBy (operations w v)) :
    ∀ x y z, (∀ q, relation P (x q) (y q) (z q)) →
      relation P (w x) (w y) (Relations.productOperation v z) := by
  intro x y z hz
  have h := System.solutions_closed hP (fun q => assemble (x q) (y q) (z q)) hz
  have heq : Relations.productOperation (operations w v) (fun q => assemble (x q) (y q) (z q)) =
      assemble (w x) (w y) (Relations.productOperation v z) := by
    funext r
    cases r with
    | inl b => cases b <;> rfl
    | inr y => rfl
  change assemble (w x) (w y) (Relations.productOperation v z) ∈ P.Solutions
  exact heq ▸ h

theorem relation_of_endpoint_solution (P : System (Variable Y) (Carrier D A) m)
    {a b : D} {s : ∀ z : Variable Y, Carrier D A z} (hs : s ∈ P.Solutions)
    (hsa : s (.inl false) = a) (hsb : s (.inl true) = b) :
    relation P a b (fun y => s (.inr y)) := by
  have h := assemble_eta s
  rw [hsa, hsb] at h
  exact h.symm ▸ hs

theorem assemble_restricted (P : System (Variable Y) (Carrier D A) m)
    (B : Set D) (C : ∀ y, Set (A y)) {a b : D} {t : ∀ y, A y}
    (ha : a ∈ B) (hb : b ∈ B) (ht : t ∈ domainProduct C) (hR : relation P a b t) :
    assemble a b t ∈ P.restrictedSolutions (domains B C) := by
  refine ⟨hR, ?_⟩
  intro z
  cases z with
  | inl b => cases b; exact ha; exact hb
  | inr y => exact ht y

theorem diagonal_internal_witness (P : System (Variable Y) (Carrier D A) m)
    (B : Set D) (C : ∀ y, Set (A y)) {a : D}
    (hdiag : ∃ s ∈ P.restrictedSolutions (domains B C),
      s (.inl false) = a ∧ s (.inl true) = a) :
    ∃ t ∈ domainProduct C, relation P a a t := by
  obtain ⟨s, hs, hsa, hsb⟩ := hdiag
  exact ⟨fun y => s (.inr y), fun y => hs.2 (.inr y),
    relation_of_endpoint_solution P hs.1 hsa hsb⟩

/-- Three actual restricted assignments, with consecutive endpoint values. -/
def HasThreeStepReducedPath (P : System (Variable Y) (Carrier D A) m)
    (B : Set D) (C : ∀ y, Set (A y)) (a b : D) : Prop :=
  ∃ x ∈ B, ∃ y ∈ B,
    ∃ s₀ ∈ P.restrictedSolutions (domains B C),
    ∃ s₁ ∈ P.restrictedSolutions (domains B C),
    ∃ s₂ ∈ P.restrictedSolutions (domains B C),
      s₀ (.inl false) = a ∧ s₀ (.inl true) = x ∧
      s₁ (.inl false) = x ∧ s₁ (.inl true) = y ∧
      s₂ (.inl false) = y ∧ s₂ (.inl true) = b

theorem threeStep_of_internal_witnesses (P : System (Variable Y) (Carrier D A) m)
    (B : Set D) (C : ∀ y, Set (A y)) {a b : D} (ha : a ∈ B) (hb : b ∈ B)
    (hpath : ∃ x ∈ B, ∃ y ∈ B, ∃ z₀ ∈ domainProduct C,
      ∃ z₁ ∈ domainProduct C, ∃ z₂ ∈ domainProduct C,
      relation P a x z₀ ∧ relation P x y z₁ ∧ relation P y b z₂) :
    HasThreeStepReducedPath P B C a b := by
  obtain ⟨x, hx, y, hy, z₀, hz₀, z₁, hz₁, z₂, hz₂, h₀, h₁, h₂⟩ := hpath
  exact ⟨x, hx, y, hy,
    assemble a x z₀, assemble_restricted P B C ha hx hz₀ h₀,
    assemble x y z₁, assemble_restricted P B C hx hy hz₁ h₁,
    assemble y b z₂, assemble_restricted P B C hy hb hz₂ h₂,
    rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem binaryAbsorbing_three_step (P : System (Variable Y) (Carrier D A) m)
    (w : (Fin k → D) → D) (v : ∀ y, (Fin k → A y) → A y)
    (hP : ∀ j, (P.constraint j).PreservedBy (operations w v)) (hw : IsIdempotent w)
    (B : Set D) (hB : IsSubuniverse w B) (C : ∀ y, Set (A y))
    (hC : ∀ y, IsSubuniverse (v y) (C y)) (term : AlgebraTerm k (Fin 2))
    (ht : ∀ y, AbsorbsWith (v y) Set.univ (C y) term)
    {a b : D} (ha : a ∈ B) (hb : b ∈ B)
    (hdiag : ∀ d ∈ B, ∃ s ∈ P.restrictedSolutions (domains B C),
      s (.inl false) = d ∧ s (.inl true) = d)
    (hab : ∃ s ∈ P.Solutions, s (.inl false) = a ∧ s (.inl true) = b) :
    HasThreeStepReducedPath P B C a b := by
  obtain ⟨s, hs, hsa, hsb⟩ := hab
  apply threeStep_of_internal_witnesses P B C ha hb
  exact reflexive_binaryAbsorbing_three_step hw hB (relation_closed P w v hP)
    (domainProduct_binaryAbsorbs v C hC term ht) ha hb
    (diagonal_internal_witness P B C (hdiag a ha))
    (diagonal_internal_witness P B C (hdiag b hb))
    ⟨fun y => s (.inr y), relation_of_endpoint_solution P hs hsa hsb⟩

theorem central_three_step [Fintype Y] [∀ y, Finite (A y)]
    (P : System (Variable Y) (Carrier D A) m)
    (w : (Fin k → D) → D) (v : ∀ y, (Fin k → A y) → A y)
    (hP : ∀ j, (P.constraint j).PreservedBy (operations w v)) (hw : IsIdempotent w) (hk : 2 ≤ k)
    (B : Set D) (hB : IsSubuniverse w B) (C : ∀ y, Set (A y))
    (hC : ∀ y, IsCenter (v y) (C y)) (hne : ∀ y, (C y).Nonempty)
    {a b : D} (ha : a ∈ B) (hb : b ∈ B)
    (hdiag : ∀ d ∈ B, ∃ s ∈ P.restrictedSolutions (domains B C),
      s (.inl false) = d ∧ s (.inl true) = d)
    (hab : ∃ s ∈ P.Solutions, s (.inl false) = a ∧ s (.inl true) = b) :
    HasThreeStepReducedPath P B C a b := by
  obtain ⟨s, hs, hsa, hsb⟩ := hab
  apply threeStep_of_internal_witnesses P B C ha hb
  exact reflexive_central_three_step hw hk hB (relation_closed P w v hP)
    (domainProduct_center v C hC hne) ha hb
    (diagonal_internal_witness P B C (hdiag a ha))
    (diagonal_internal_witness P B C (hdiag b hb))
    ⟨fun y => s (.inr y), relation_of_endpoint_solution P hs hsa hsb⟩

end ImpDichotomy.CSP.Heterogeneous.GroupedEndpoints
