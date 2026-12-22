import ImpDichotomy.CSP.CenterDoubling

/-!
# Literal first/tail/last essential relations and center doubling

The tail may have any finite index type. One doubling replaces it by the
disjoint sum of two copies, so all copied coordinates and their exceptional
witnesses remain explicit. The first and last carriers may differ.
-/

namespace ImpDichotomy.CSP.AlgebraicReductions

open Algebra

variable {A D E J : Type} {r : ℕ}

def endGood (C : Set A) (B : Set D) : Set (A × (J → D)) :=
  {p | p.1 ∈ C ∧ ∀ j, p.2 j ∈ B}

def endOmit (C : Set A) (B : Set D) : Option J → Set (A × (J → D))
  | none => {p | ∀ j, p.2 j ∈ B}
  | some j => {p | p.1 ∈ C ∧ ∀ k, k ≠ j → p.2 k ∈ B}

/-- An actual essential relation on `A × D^J × E`, with restrictions
`C`, `B` at each tail coordinate, and `Z` at the last coordinate. -/
abbrev EndEssential (C : Set A) (B : Set D) (Z : Set E)
    (R : Set ((A × (J → D)) × E)) : Prop :=
  BlockEssential (endGood C B) (endOmit C B) Z R

def doubledEndRelation (R : Set (((A × (J → D))) × E)) (σ : Set (E × E)) :
    Set ((A × (Sum J J → D)) × A) :=
  {p | ((p.1.1, fun j => p.1.2 (.inl j)),
    (p.2, fun j => p.1.2 (.inr j))) ∈ centerDouble R σ}

theorem doubledEndRelation_compatible
    {wA : (Fin r → A) → A} {wD : (Fin r → D) → D}
    {R : Set (((A × (J → D))) × E)} {σ : Set (E × E)}
    (hdouble : CompatibleRelation (productOperation wA (powerOperation wD))
      (productOperation wA (powerOperation wD)) (centerDouble R σ)) :
    CompatibleRelation (productOperation wA (powerOperation wD)) wA
      (doubledEndRelation R σ) := by
  intro a b hab
  exact hdouble (fun i => ((a i).1, fun j => (a i).2 (.inl j)))
    (fun i => (b i, fun j => (a i).2 (.inr j))) hab

theorem doubledEndRelation_essential
    {C : Set A} {B : Set D} {R : Set (((A × (J → D))) × E)} {σ : Set (E × E)}
    (hdouble : DoubledBlockEssential (endGood C B) (endOmit C B) (centerDouble R σ)) :
    EndEssential C B C (doubledEndRelation R σ) := by
  classical
  constructor
  · intro p hp a ha hR
    exact hdouble.no_full (p.1, fun j => p.2 (.inl j))
      ⟨hp.1, fun j => hp.2 (.inl j)⟩ (a, fun j => p.2 (.inr j))
      ⟨ha, fun j => hp.2 (.inr j)⟩ hR
  · obtain ⟨u, hu, v, hv, huv⟩ := hdouble.right_witness none
    refine ⟨(u.1, Sum.elim u.2 v.2), ⟨hu.1, ?_⟩, v.1, ?_⟩
    · intro j
      cases j with
      | inl j => exact hu.2 j
      | inr j => exact hv j
    · exact huv
  · intro i
    cases i with
    | none =>
        obtain ⟨u, hu, v, hv, huv⟩ := hdouble.left_witness none
        refine ⟨(u.1, Sum.elim u.2 v.2), ?_, v.1, hv.1, huv⟩
        intro j
        cases j with
        | inl j => exact hu j
        | inr j => exact hv.2 j
    | some j =>
        cases j with
        | inl j =>
            obtain ⟨u, hu, v, hv, huv⟩ := hdouble.left_witness (some j)
            refine ⟨(u.1, Sum.elim u.2 v.2), ⟨hu.1, ?_⟩, v.1, hv.1, huv⟩
            intro k hkj
            cases k with
            | inl k => exact hu.2 k (fun heq => hkj (congrArg Sum.inl heq))
            | inr k => exact hv.2 k
        | inr j =>
            obtain ⟨u, hu, v, hv, huv⟩ := hdouble.right_witness (some j)
            refine ⟨(u.1, Sum.elim u.2 v.2), ⟨hu.1, ?_⟩, v.1, hv.1, huv⟩
            intro k hkj
            cases k with
            | inl k => exact hu.2 k
            | inr k => exact hv.2 k (fun heq => hkj (congrArg Sum.inr heq))

/-- Full center-doubling, with the literal doubled coordinate index.
The finite subrelation selected in the proof is not an extra hypothesis. -/
theorem exists_doubled_endEssential [Finite A] [Finite D] [Finite E] [Finite J]
    {wA : (Fin r → A) → A} {wD : (Fin r → D) → D} {wE : (Fin r → E) → E}
    {C : Set A} {B : Set D} {Z : Set E} {R : Set ((A × (J → D)) × E)}
    (hR : CompatibleRelation (productOperation wA (powerOperation wD)) wE R)
    (hE : EndEssential C B Z R) (hZ : IsCenter wE Z) :
    ∃ R' : Set ((A × (Sum J J → D)) × A),
      CompatibleRelation (productOperation wA (powerOperation wD)) wA R' ∧
      EndEssential C B C R' := by
  obtain ⟨S, _, b, _, hdouble, hessential⟩ := exists_essential_center_double hR hE hZ
  exact ⟨doubledEndRelation S (centralPairClosure wE Z b),
    doubledEndRelation_compatible hdouble, doubledEndRelation_essential hessential⟩

end ImpDichotomy.CSP.AlgebraicReductions
