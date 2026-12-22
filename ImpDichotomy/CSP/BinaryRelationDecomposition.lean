import ImpDichotomy.CSP.EndpointBridges
import ImpDichotomy.CSP.RelationCoordinateCharts

/-!
# Exact reconstruction from binary coordinate projections

These elementary projection lemmas support the arity induction in Zhuk
Lemma 7.13. A functional binary coordinate can be removed and restored
uniquely. If every distinct binary projection is full, a binary-decomposable
proper-coordinate projection is full as well. All projected tuples and
their original witnesses are explicit.
-/

namespace ImpDichotomy.CSP.Relations

open Algebra

variable {I : Type} {A : I → Type} {r : ℕ}

def IsBinaryDecomposable (R : Set (∀ i, A i)) : Prop :=
  ∀ a : ∀ i, A i, (∀ i j, (a i, a j) ∈ binaryProjection R i j) → a ∈ R

theorem binaryProjection_compatible (w : ∀ i, (Fin r → A i) → A i)
    {R : Set (∀ i, A i)} (hR : IsSubuniverse (productOperation w) R) (i j : I) :
    CompatibleRelation (w i) (w j) (binaryProjection R i j) := by
  classical
  intro a b hab
  choose row hrow hi hj using hab
  exact ⟨productOperation w row, hR row hrow, congrArg (w i) (funext hi),
    congrArg (w j) (funext hj)⟩

theorem IsSubdirectRelation.binaryProjection {R : Set (∀ i, A i)}
    (hR : IsSubdirectRelation R) (i j : I) : IsSubdirect (binaryProjection R i j) := by
  constructor
  · intro a
    obtain ⟨row, hrow, hi⟩ := hR i a
    exact ⟨row j, row, hrow, hi, rfl⟩
  · intro b
    obtain ⟨row, hrow, hj⟩ := hR j b
    exact ⟨row i, row, hrow, rfl, hj⟩

theorem IsSubdirectRelation.project {R : Set (∀ i, A i)}
    (hR : IsSubdirectRelation R) (S : Finset I) : IsSubdirectRelation (projectRelation R S) := by
  intro i a
  obtain ⟨row, hrow, hi⟩ := hR i.val a
  exact ⟨restrictTuple S row, ⟨row, hrow, rfl⟩, hi⟩

theorem binaryDecomposable_of_functional_pair {R : Set (∀ i, A i)}
    (p q : I) (hpq : p ≠ q) (S : Finset I) (hS : ∀ i, i ∈ S ↔ i ≠ q)
    (hproject : IsBinaryDecomposable (projectRelation R S))
    (hfunctional : ∀ x y y', (x, y) ∈ binaryProjection R p q →
      (x, y') ∈ binaryProjection R p q → y = y') : IsBinaryDecomposable R := by
  intro a ha
  have hsmall : restrictTuple S a ∈ projectRelation R S := by
    apply hproject
    intro i j
    obtain ⟨row, hrow, hi, hj⟩ := ha i.val j.val
    exact ⟨restrictTuple S row, ⟨row, hrow, rfl⟩, hi, hj⟩
  obtain ⟨b, hb, hba⟩ := hsmall
  have hbp : b p = a p := congrFun hba ⟨p, (hS p).mpr hpq⟩
  have hbq : b q = a q := hfunctional (a p) (b q) (a q)
    ⟨b, hb, hbp, rfl⟩ (ha p q)
  have heq : b = a := by
    funext i
    by_cases hi : i = q
    · subst i
      exact hbq
    · exact congrFun hba ⟨i, (hS i).mpr hi⟩
  exact heq ▸ hb

theorem projection_eq_univ_of_full_binary {R : Set (∀ i, A i)}
    (hR : IsSubdirectRelation R)
    (hfull : ∀ i j, i ≠ j → binaryProjection R i j = Set.univ)
    (S : Finset I) (hproject : IsBinaryDecomposable (projectRelation R S)) :
    projectRelation R S = Set.univ := by
  classical
  apply Set.eq_univ_of_forall
  intro a
  apply hproject
  intro i j
  by_cases hij : i = j
  · subst j
    obtain ⟨row, hrow, hi⟩ := hR i.val (a i)
    exact ⟨restrictTuple S row, ⟨row, hrow, rfl⟩, hi, hi⟩
  · have hval : i.val ≠ j.val := fun h => hij (Subtype.ext h)
    have hmem : (a i, a j) ∈ binaryProjection R i.val j.val :=
      (hfull i.val j.val hval).symm ▸ Set.mem_univ _
    obtain ⟨row, hrow, hi, hj⟩ := hmem
    exact ⟨restrictTuple S row, ⟨row, hrow, rfl⟩, hi, hj⟩

theorem binaryDecomposable_of_two_indices {R : Set (∀ i, A i)}
    (p q : I) (hcover : ∀ i, i = p ∨ i = q) : IsBinaryDecomposable R := by
  intro a ha
  obtain ⟨row, hrow, hp, hq⟩ := ha p q
  have heq : row = a := by
    funext i
    rcases hcover i with rfl | rfl
    · exact hp
    · exact hq
  exact heq ▸ hrow

theorem binaryDecomposable_of_card_le_two [Fintype I]
    {R : Set (∀ i, A i)} (hne : R.Nonempty) (hcard : Fintype.card I ≤ 2) :
    IsBinaryDecomposable R := by
  classical
  have hcases : Fintype.card I = 0 ∨ Fintype.card I = 1 ∨ Fintype.card I = 2 := by omega
  rcases hcases with hzero | hone | htwo
  · letI : IsEmpty I := Fintype.card_eq_zero_iff.mp hzero
    intro a _
    obtain ⟨b, hb⟩ := hne
    have heq : b = a := funext (fun i => isEmptyElim i)
    exact heq ▸ hb
  · have hone' : (Finset.univ : Finset I).card = 1 := by simpa using hone
    obtain ⟨p, hp⟩ := Finset.card_eq_one.mp hone'
    apply binaryDecomposable_of_two_indices p p
    intro i
    left
    have hi : i ∈ ({p} : Finset I) := hp ▸ Finset.mem_univ i
    exact Finset.mem_singleton.mp hi
  · have htwo' : (Finset.univ : Finset I).card = 2 := by simpa using htwo
    obtain ⟨p, q, _, hpq⟩ := Finset.card_eq_two.mp htwo'
    apply binaryDecomposable_of_two_indices p q
    intro i
    have hi : i ∈ ({p, q} : Finset I) := hpq ▸ Finset.mem_univ i
    simpa only [Finset.mem_insert, Finset.mem_singleton] using hi

end ImpDichotomy.CSP.Relations
