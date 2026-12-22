import ImpDichotomy.CSP.EssentialAbsorptionBounds

/-!
# Centers exclude essential relations around an absorbing block

This proves Zhuk Corollary 7.10.1, including its finite iterated doubling
argument. The tail index is an actual repeated disjoint sum. Its size
eventually exceeds the positive arity of the given absorbing term, while
every iteration still yields an essential compatible relation. Restricting
the two endpoints to their center then contradicts that arity bound.
-/

namespace ImpDichotomy.CSP.AlgebraicReductions

open Algebra

variable {A D E J : Type} {r : ℕ}

def DoubleIndex (J : Type) : ℕ → Type
  | 0 => J
  | n + 1 => Sum (DoubleIndex J n) (DoubleIndex J n)

instance doubleIndexFintype [Fintype J] : (n : ℕ) → Fintype (DoubleIndex J n)
  | 0 => inferInstanceAs (Fintype J)
  | n + 1 => by
      letI := doubleIndexFintype n
      exact inferInstanceAs (Fintype (Sum (DoubleIndex J n) (DoubleIndex J n)))

theorem doubleIndex_card_ge [Fintype J] [Nonempty J] (n : ℕ) :
    n + 1 ≤ Fintype.card (DoubleIndex J n) := by
  induction n with
  | zero =>
      change 1 ≤ Fintype.card J
      exact Fintype.card_pos_iff.mpr inferInstance
  | succ n ih =>
      change n + 1 + 1 ≤ Fintype.card (Sum (DoubleIndex J n) (DoubleIndex J n))
      rw [Fintype.card_sum]
      omega

theorem exists_iterated_endEssential [Finite A] [Finite D] [Fintype J]
    {wA : (Fin r → A) → A} {wD : (Fin r → D) → D}
    {C : Set A} {B : Set D} {R : Set ((A × (J → D)) × A)}
    (hR : CompatibleRelation (productOperation wA (powerOperation wD)) wA R)
    (hE : EndEssential C B C R) (hC : IsCenter wA C) (n : ℕ) :
    ∃ S : Set ((A × (DoubleIndex J n → D)) × A),
      CompatibleRelation (productOperation wA (powerOperation wD)) wA S ∧
      EndEssential C B C S := by
  induction n with
  | zero => exact ⟨R, hR, hE⟩
  | succ n ih =>
      obtain ⟨S, hS, hSE⟩ := ih
      exact exists_doubled_endEssential hS hSE hC

def centerRestrictedTail (C : Set A) (R : Set ((A × (J → D)) × A)) : Set (J → D) :=
  {t | ∃ a ∈ C, ∃ e ∈ C, ((a, t), e) ∈ R}

theorem centerRestrictedTail_closed
    {wA : (Fin r → A) → A} {wD : (Fin r → D) → D}
    {C : Set A} {R : Set ((A × (J → D)) × A)}
    (hC : IsSubuniverse wA C)
    (hR : CompatibleRelation (productOperation wA (powerOperation wD)) wA R) :
    IsSubuniverse (powerOperation wD) (centerRestrictedTail C R) := by
  classical
  intro t ht
  choose a ha e he hrow using ht
  exact ⟨wA a, hC a ha, wA e, hC e he,
    hR (fun i => (a i, t i)) e hrow⟩

theorem EndEssential.restrictedTail_essential
    {C : Set A} {B : Set D} {R : Set ((A × (J → D)) × A)}
    (hE : EndEssential C B C R) : RelativeEssential B (centerRestrictedTail C R) := by
  constructor
  · intro t ht htB
    obtain ⟨a, ha, e, he, hrow⟩ := ht
    exact hE.no_full (a, t) ⟨ha, htB⟩ e he hrow
  · intro j
    obtain ⟨u, hu, e, he, hrow⟩ := hE.other_witness (some j)
    exact ⟨u.2, ⟨u.1, hu.1, e, he, hrow⟩, hu.2⟩

/-- There is no compatible `(C, B, …, B, Z)`-essential relation with at
least one tail coordinate, when the endpoints are centers and `B` absorbs.
This is the exact form needed in Corollary 7.10.1 and its repetitions. -/
theorem false_of_centers_absorbing_endEssential
    [Finite A] [Finite D] [Finite E] [Fintype J] [Nonempty J]
    {wA : (Fin r → A) → A} {wD : (Fin r → D) → D} {wE : (Fin r → E) → E}
    {C : Set A} {B : Set D} {Z : Set E} {R : Set ((A × (J → D)) × E)}
    (hR : CompatibleRelation (productOperation wA (powerOperation wD)) wE R)
    (hE : EndEssential C B Z R) (hC : IsCenter wA C) (hZ : IsCenter wE Z)
    (hB : Absorbs wD Set.univ B) : False := by
  classical
  obtain ⟨n, hn, term, ht⟩ := hB.witness
  obtain ⟨S, hS, hSE⟩ := exists_doubled_endEssential hR hE hZ
  obtain ⟨T, hT, hTE⟩ := exists_iterated_endEssential hS hSE hC n
  have hbound := hTE.restrictedTail_essential.arity_lt_absorbingTerm
    (centerRestrictedTail_closed hC.closed hT) hn term ht
  have hlarge := doubleIndex_card_ge (J := Sum J J) n
  omega

end ImpDichotomy.CSP.AlgebraicReductions
