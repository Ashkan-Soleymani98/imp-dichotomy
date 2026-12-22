import ImpDichotomy.CSP.CenterTransport

/-!
# Checked empty-intersection edge case for printed center transport

Zhuk 1704.01914v11 Definition 3.5 requires a subdirect witness relation.
The two singletons of the Boolean majority algebra are centers. Restrict
the false singleton center to the true singleton subalgebra: the result
is empty, and cannot be a center of that singleton algebra.

Thus Lemma 7.28 and Theorem 7.30 need a nonempty-intersection convention
when read with the literal subdirect definition. The same fixture is
the pp-instance of Lemma 7.6 consisting of `x = true` and an unrestricted
Boolean unary constraint, with only the latter replaced by `x = false`.
The original unary solution algebra is the true singleton; the replaced
relation is empty. The development keeps nonempty transport explicit and
records empty intersections as feasibility obstructions.
-/

namespace ImpDichotomy.CSP.AlgebraicReductions.EmptyCenterFixture

open Algebra

def majority (a : Fin 3 → Bool) : Bool :=
  (a 0 && a 1) || (a 0 && a 2) || (a 1 && a 2)

theorem majority_special : IsSpecialWeakNearUnanimity majority := by
  unfold IsSpecialWeakNearUnanimity IsWeakNearUnanimity pointed oneException
  decide

theorem majority_complement (a : Fin 3 → Bool) :
    majority (fun i => !(a i)) = !(majority a) := by
  revert a
  decide

theorem term_complement {J : Type} (term : AlgebraTerm 3 J) (a : J → Bool) :
    term.eval majority (fun i => !(a i)) = !(term.eval majority a) := by
  induction term with
  | var i => rfl
  | node children ih =>
      change majority (fun i => (children i).eval majority (fun j => !(a j))) =
        !(majority (fun i => (children i).eval majority a))
      rw [show (fun i => (children i).eval majority (fun j => !(a j))) =
        (fun i => !((children i).eval majority a)) from funext ih]
      exact majority_complement _

theorem majority_no_binary : NoProperBinaryAbsorber majority := by
  intro B hBne hB
  obtain ⟨b, hb⟩ := hBne
  obtain ⟨term, ht⟩ := hB.witness
  let u := term.eval majority ![b, !b]
  have hu : u ∈ B := binary_absorbsWith_left ht (Set.subset_univ _) hb (Set.mem_univ _)
  have hright : term.eval majority ![!b, b] ∈ B :=
    binary_absorbsWith_right ht (Set.subset_univ _) (Set.mem_univ _) hb
  have hargs : (fun i : Fin 2 => !((![b, !b] : Fin 2 → Bool) i)) = ![!b, b] := by
    funext i
    fin_cases i <;> simp
  have hneg := term_complement term ![b, !b]
  rw [hargs] at hneg
  have hnu : (!u) ∈ B := hneg ▸ hright
  apply Set.eq_univ_of_forall
  intro a
  have hcases : a = u ∨ a = !u := by cases a <;> cases u <;> decide
  rcases hcases with rfl | rfl
  · exact hu
  · exact hnu

theorem false_singleton_center : IsCenter majority ({false} : Set Bool) := by
  refine ⟨majority_special, ⟨{
    carrier := Bool
    finite := inferInstance
    operation := majority
    special := majority_special
    relation := {p | p.1 = false ∨ p.2 = true}
    compatible := ?_
    subdirect := ⟨fun a => ⟨true, Or.inr rfl⟩, fun b => ⟨false, Or.inl rfl⟩⟩
    no_binary_absorber := majority_no_binary
    center_eq := ?_
  }⟩⟩
  · change ∀ a b : Fin 3 → Bool,
      (∀ i, a i = false ∨ b i = true) → majority a = false ∨ majority b = true
    decide
  · ext a
    cases a <;> decide

theorem true_singleton_center : IsCenter majority ({true} : Set Bool) := by
  refine ⟨majority_special, ⟨{
    carrier := Bool
    finite := inferInstance
    operation := majority
    special := majority_special
    relation := {p | p.1 = true ∨ p.2 = false}
    compatible := ?_
    subdirect := ⟨fun a => ⟨false, Or.inr rfl⟩, fun b => ⟨true, Or.inl rfl⟩⟩
    no_binary_absorber := majority_no_binary
    center_eq := ?_
  }⟩⟩
  · change ∀ a b : Fin 3 → Bool,
      (∀ i, a i = true ∨ b i = false) → majority a = true ∨ majority b = false
    decide
  · ext a
    cases a <;> decide

theorem center_full_on_subsingleton {D : Type} [Subsingleton D] {k : ℕ}
    {w : (Fin k → D) → D} {C : Set D} (hC : IsCenter w C) : C = Set.univ := by
  obtain ⟨_, ⟨witness⟩⟩ := hC
  apply Set.eq_univ_of_forall
  intro a
  apply (witness.mem_iff a).mpr
  intro b
  obtain ⟨a', ha'⟩ := witness.subdirect.2 b
  exact (Subsingleton.elim a' a) ▸ ha'

def trueClosed : IsSubuniverse majority ({true} : Set Bool) :=
  isSubuniverse_singleton majority_special.1.1 true

theorem restricted_false_singleton_not_center :
    ¬ IsCenter (restrictedOperation trueClosed)
      {a : ({true} : Set Bool) | a.val ∈ ({false} : Set Bool)} := by
  intro hcenter
  letI : Subsingleton ({true} : Set Bool) := ⟨fun a b => Subtype.ext
    ((Set.mem_singleton_iff.mp a.property).trans (Set.mem_singleton_iff.mp b.property).symm)⟩
  have hfull := center_full_on_subsingleton hcenter
  have hmem : (⟨true, rfl⟩ : ({true} : Set Bool)) ∈
      {a : ({true} : Set Bool) | a.val ∈ ({false} : Set Bool)} :=
    hfull.symm ▸ Set.mem_univ _
  have hbad : true = false := hmem
  cases hbad

end ImpDichotomy.CSP.AlgebraicReductions.EmptyCenterFixture
