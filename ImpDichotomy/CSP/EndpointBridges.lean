import ImpDichotomy.CSP.RelationBridges

/-!
# Bridges from actual rectangular relations

Zhuk Lemma 8.20 and the existence assertion in Lemma 8.21(1).  The bridge
is the relation defined by two actual tuples of `R` agreeing in every
internal coordinate.  Its diagonal is exactly the actual endpoint
projection, including all existential witnesses.
-/

namespace ImpDichotomy.CSP.Relations

open Algebra

variable {I : Type} {A : I → Type} {k : ℕ} [DecidableEq I]

def binaryProjection (R : Set (∀ i, A i)) (i j : I) : Set (A i × A j) :=
  {p | ∃ a ∈ R, a i = p.1 ∧ a j = p.2}

def endpointBridge (R : Set (∀ i, A i)) (i j : I) :
    Set ((A i × A i) × (A j × A j)) :=
  {p | ∃ a ∈ R, ∃ b ∈ R,
    (∀ q, q ≠ i → q ≠ j → a q = b q) ∧
    a i = p.1.1 ∧ b i = p.1.2 ∧ a j = p.2.1 ∧ b j = p.2.2}

omit [DecidableEq I] in
theorem endpointBridge_diagonal (R : Set (∀ i, A i)) (i j : I) :
    bridgeDiagonal (endpointBridge R i j) = binaryProjection R i j := by
  ext p
  constructor
  · rintro ⟨a, ha, _, _, _, hai, _, haj, _⟩
    exact ⟨a, ha, hai, haj⟩
  · rintro ⟨a, ha, hai, haj⟩
    exact ⟨a, ha, a, ha, fun _ _ _ => rfl, hai, hai, haj, haj⟩

omit [DecidableEq I] in
theorem endpointBridge_compatible (w : ∀ i, (Fin k → A i) → A i)
    {R : Set (∀ i, A i)} (hR : IsSubuniverse (productOperation w) R) (i j : I) :
    CompatibleRelation (Algebra.productOperation (w i) (w i))
      (Algebra.productOperation (w j) (w j)) (endpointBridge R i j) := by
  classical
  intro a b hab
  choose u hu v hv hoff hui hvi huj hvj using hab
  refine ⟨productOperation w u, hR u hu, productOperation w v, hR v hv, ?_, ?_, ?_, ?_, ?_⟩
  · intro q hqi hqj
    exact congrArg (w q) (funext (fun r => hoff r q hqi hqj))
  · exact congrArg (w i) (funext hui)
  · exact congrArg (w i) (funext hvi)
  · exact congrArg (w j) (funext huj)
  · exact congrArg (w j) (funext hvj)

theorem endpointBridge_left_stable
    {R : Set (∀ i, A i)} {i j : I} (hij : i ≠ j) (hrect : RectangularAt R i)
    (a₁ a₂ a₁' a₂' : A i) (b₁ b₂ : A j)
    (h₁ : (a₁, a₁') ∈ coordinateFork R i) (h₂ : (a₂, a₂') ∈ coordinateFork R i)
    (hB : ((a₁, a₂), (b₁, b₂)) ∈ endpointBridge R i j) :
    ((a₁', a₂'), (b₁, b₂)) ∈ endpointBridge R i j := by
  obtain ⟨u, hu, v, hv, hoff, hui, hvi, huj, hvj⟩ := hB
  have hu' : Function.update u i a₁' ∈ R := hrect u hu a₁' (hui.symm ▸ h₁)
  have hv' : Function.update v i a₂' ∈ R := hrect v hv a₂' (hvi.symm ▸ h₂)
  refine ⟨Function.update u i a₁', hu', Function.update v i a₂', hv', ?_,
    Function.update_self _ _ _, Function.update_self _ _ _, ?_, ?_⟩
  · intro q hqi hqj
    simpa only [Function.update_of_ne hqi] using hoff q hqi hqj
  · exact (Function.update_of_ne hij.symm _ _).trans huj
  · exact (Function.update_of_ne hij.symm _ _).trans hvj

theorem endpointBridge_right_stable
    {R : Set (∀ i, A i)} {i j : I} (hij : i ≠ j) (hrect : RectangularAt R j)
    (a₁ a₂ : A i) (b₁ b₂ b₁' b₂' : A j)
    (h₁ : (b₁, b₁') ∈ coordinateFork R j) (h₂ : (b₂, b₂') ∈ coordinateFork R j)
    (hB : ((a₁, a₂), (b₁, b₂)) ∈ endpointBridge R i j) :
    ((a₁, a₂), (b₁', b₂')) ∈ endpointBridge R i j := by
  obtain ⟨u, hu, v, hv, hoff, hui, hvi, huj, hvj⟩ := hB
  have hu' : Function.update u j b₁' ∈ R := hrect u hu b₁' (huj.symm ▸ h₁)
  have hv' : Function.update v j b₂' ∈ R := hrect v hv b₂' (hvj.symm ▸ h₂)
  refine ⟨Function.update u j b₁', hu', Function.update v j b₂', hv', ?_, ?_, ?_,
    Function.update_self _ _ _, Function.update_self _ _ _⟩
  · intro q hqi hqj
    simpa only [Function.update_of_ne hqj] using hoff q hqi hqj
  · exact (Function.update_of_ne hij _ _).trans hui
  · exact (Function.update_of_ne hij _ _).trans hvi

theorem update_update_eq_of_agree_off_two
    (a b : ∀ i, A i) {i j : I} (_hij : i ≠ j)
    (hoff : ∀ q, q ≠ i → q ≠ j → a q = b q) :
    Function.update (Function.update a i (b i)) j (b j) = b := by
  funext q
  by_cases hqj : q = j
  · subst q
    exact Function.update_self _ _ _
  · rw [Function.update_of_ne hqj]
    by_cases hqi : q = i
    · subst q
      exact Function.update_self _ _ _
    · exact (Function.update_of_ne hqi _ _).trans (hoff q hqi hqj)

theorem coordinateFork_iff_of_agree_off_two
    {R : Set (∀ i, A i)} {i j : I} (hij : i ≠ j)
    (hrecti : RectangularAt R i) (hrectj : RectangularAt R j)
    {a b : ∀ i, A i} (ha : a ∈ R) (hb : b ∈ R)
    (hoff : ∀ q, q ≠ i → q ≠ j → a q = b q) :
    (a i, b i) ∈ coordinateFork R i ↔ (a j, b j) ∈ coordinateFork R j := by
  constructor
  · intro hf
    have haup := hrecti a ha (b i) hf
    refine ⟨Function.update a i (b i), haup, Function.update_of_ne hij.symm _ _, ?_⟩
    rw [update_update_eq_of_agree_off_two a b hij hoff]
    exact hb
  · intro hf
    have haup := hrectj a ha (b j) hf
    refine ⟨Function.update a j (b j), haup, Function.update_of_ne hij _ _, ?_⟩
    rw [update_update_eq_of_agree_off_two a b hij.symm (fun q hqj hqi => hoff q hqi hqj)]
    exact hb

theorem endpointBridge_left_projection
    {R : Set (∀ i, A i)} {i j : I} (hij : i ≠ j) :
    coordinateFork R i ⊆ Prod.fst '' endpointBridge R i j := by
  rintro ⟨a₁, a₂⟩ ⟨u, hu, hui, hv⟩
  refine ⟨((a₁, a₂), (u j, u j)), ?_, rfl⟩
  refine ⟨u, hu, Function.update u i a₂, hv, ?_, hui,
    Function.update_self _ _ _, rfl, Function.update_of_ne hij.symm _ _⟩
  intro q hqi _
  exact (Function.update_of_ne hqi _ _).symm

theorem endpointBridge_right_projection
    {R : Set (∀ i, A i)} {i j : I} (hij : i ≠ j) :
    coordinateFork R j ⊆ Prod.snd '' endpointBridge R i j := by
  rintro ⟨b₁, b₂⟩ ⟨u, hu, huj, hv⟩
  refine ⟨((u i, u i), (b₁, b₂)), ?_, rfl⟩
  refine ⟨u, hu, Function.update u j b₂, hv, ?_, rfl,
    Function.update_of_ne hij _ _, huj, Function.update_self _ _ _⟩
  intro q _ hqj
  exact (Function.update_of_ne hqj _ _).symm

/-- Lemma 8.20: an actual missing tuple with two one-coordinate repairs
produces a bridge whose diagonal is the actual endpoint projection. -/
theorem endpointBridge_isBridge
    {w : ∀ i, (Fin k → A i) → A i} {R : Set (∀ i, A i)}
    (hR : IsSubuniverse (productOperation w) R) (hsub : IsSubdirectRelation R)
    {i j : I} (hij : i ≠ j) (hrecti : RectangularAt R i) (hrectj : RectangularAt R j)
    {a : ∀ i, A i} (ha : a ∉ R) {b : A i} {c : A j}
    (hb : Function.update a i b ∈ R) (hc : Function.update a j c ∈ R) :
    IsBridge (coordinateCongruence w hR hsub i hrecti)
      (coordinateCongruence w hR hsub j hrectj) (endpointBridge R i j) := by
  have hwitness : ((b, a i), (a j, c)) ∈ endpointBridge R i j := by
    refine ⟨Function.update a i b, hb, Function.update a j c, hc, ?_,
      Function.update_self _ _ _, Function.update_of_ne hij _ _,
      Function.update_of_ne hij.symm _ _, Function.update_self _ _ _⟩
    intro q hqi hqj
    simp only [Function.update_of_ne hqi, Function.update_of_ne hqj]
  have hnoti : (b, a i) ∉ coordinateFork R i := by
    intro hf
    have hback := hrecti (Function.update a i b) hb (a i) (by
      simpa only [Function.update_self] using hf)
    rw [Function.update_idem, Function.update_eq_self] at hback
    exact ha hback
  have hnotj : (a j, c) ∉ coordinateFork R j := by
    intro hf
    have hback := hrectj (Function.update a j c) hc (a j) (by
      simpa only [Function.update_self] using coordinateFork_symm hf)
    rw [Function.update_idem, Function.update_eq_self] at hback
    exact ha hback
  refine ⟨endpointBridge_compatible w hR i j,
    endpointBridge_left_stable hij hrecti, endpointBridge_right_stable hij hrectj,
    ?_, ?_, ?_⟩
  · apply Set.ssubset_iff_subset_ne.mpr
    refine ⟨endpointBridge_left_projection hij, ?_⟩
    intro heq
    exact hnoti ((Eq.to_iff (congrArg (fun T => (b, a i) ∈ T) heq)).mpr
      ⟨((b, a i), (a j, c)), hwitness, rfl⟩)
  · apply Set.ssubset_iff_subset_ne.mpr
    refine ⟨endpointBridge_right_projection hij, ?_⟩
    intro heq
    exact hnotj ((Eq.to_iff (congrArg (fun T => (a j, c) ∈ T) heq)).mpr
      ⟨((b, a i), (a j, c)), hwitness, rfl⟩)
  · intro a₁ a₂ b₁ b₂ hB
    obtain ⟨u, hu, v, hv, hoff, hui, hvi, huj, hvj⟩ := hB
    change (a₁, a₂) ∈ coordinateFork R i ↔ (b₁, b₂) ∈ coordinateFork R j
    have hiff := coordinateFork_iff_of_agree_off_two hij hrecti hrectj hu hv hoff
    simpa only [hui, hvi, huj, hvj] using hiff

/-- Lemma 8.21(1), existence part: the already proved critical-to-essential
theorem supplies both repairs, so no missing-tuple premise remains. -/
theorem IsCritical.endpointBridge_isBridge [Finite (∀ i, A i)]
    {w : ∀ i, (Fin k → A i) → A i} {R : Set (∀ i, A i)}
    (hR : IsCritical w R) (hsub : IsSubdirectRelation R)
    {i j : I} (hij : i ≠ j) (hrecti : RectangularAt R i) (hrectj : RectangularAt R j) :
    IsBridge (coordinateCongruence w hR.meet_irreducible.closed hsub i hrecti)
      (coordinateCongruence w hR.meet_irreducible.closed hsub j hrectj) (endpointBridge R i j) := by
  obtain ⟨a, ha, hrepairs⟩ := isEssential_iff_exists_essentialTuple.mp hR.isEssential
  obtain ⟨b, hb⟩ := hrepairs i
  obtain ⟨c, hc⟩ := hrepairs j
  exact ImpDichotomy.CSP.Relations.endpointBridge_isBridge
    hR.meet_irreducible.closed hsub hij hrecti hrectj ha hb hc

end ImpDichotomy.CSP.Relations
