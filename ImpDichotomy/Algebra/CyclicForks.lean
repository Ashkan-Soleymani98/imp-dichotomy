import ImpDichotomy.Algebra.PrimeRotations
import ImpDichotomy.Algebra.Congruences

/-!
# Offset projections of cyclic relations

The relation `F` in Barto--Kozik Claim 4.10. Prime rotation collisions give
a fork, and simplicity then forces linkedness by the proved Claim 4.7.
-/

namespace ImpDichotomy.CyclicForks

open Algebra CyclicCriterion CyclicLifting PrimeRotations

variable {D : Type} {k p : ℕ}

def offsetRelation (R : Set (ZMod p → D)) (n : ZMod p) : Set (D × D) :=
  {ab | ∃ a ∈ R, a 0 = ab.1 ∧ a n = ab.2}

theorem offsetRelation_compatible {t : (Fin k → D) → D}
    {R : Set (ZMod p → D)} (hclosed : ClosedUnder t R) (n : ZMod p) :
    CompatibleRelation t t (offsetRelation R n) := by
  classical
  intro a b hab
  choose v hv hv0 hvn using hab
  exact ⟨fun i => t (fun j => v j i), hclosed v hv,
    congrArg t (funext hv0), congrArg t (funext hvn)⟩

theorem offsetRelation_subdirect {R : Set (ZMod p → D)}
    (hshift : TranslationInvariant R) (hfull : coordinateProjection R 0 = Set.univ)
    (n : ZMod p) : IsSubdirect (offsetRelation R n) := by
  constructor
  · intro a
    have ha : a ∈ coordinateProjection R 0 := hfull.symm ▸ Set.mem_univ a
    obtain ⟨v, hv, hv0⟩ := ha
    exact ⟨v n, v, hv, hv0, rfl⟩
  · intro b
    have hfulln : coordinateProjection R n = Set.univ :=
      (coordinateProjection_eq hshift n 0).trans hfull
    have hb : b ∈ coordinateProjection R n := hfulln.symm ▸ Set.mem_univ b
    obtain ⟨v, hv, hvn⟩ := hb
    exact ⟨v 0, v, hv, rfl, hvn⟩

/-- The linkedness assertion for the relation `F` in Claim 4.10. -/
theorem offsetRelation_isLinked [Fintype D] [NeZero p]
    (hp : p.Prime) (hsize : Fintype.card D < p)
    {t : (Fin k → D) → D} (hsimple : IsSimple t)
    {R : Set (ZMod p → D)} (hne : R.Nonempty)
    (hshift : TranslationInvariant R) (hclosed : ClosedUnder t R)
    (hfull : coordinateProjection R 0 = Set.univ)
    (hnot : ¬ ∃ b : D, (fun _ : ZMod p => b) ∈ R)
    (n : ZMod p) (hn : n ≠ 0) : IsLinked (offsetRelation R n) := by
  obtain ⟨a, ha⟩ := hne
  have hnotconstant : ¬ ∃ c : D, a = fun _ => c := by
    rintro ⟨c, hc⟩
    exact hnot ⟨c, hc ▸ ha⟩
  obtain ⟨i, j, hij, hfork⟩ := exists_collision_fork hp hsize a hnotconstant n hn
  have hfirst : (a i, a (i + n)) ∈ offsetRelation R n := by
    refine ⟨rotate i a, hshift a ha i, ?_, ?_⟩
    · simp only [rotate, zero_add]
    · exact congrArg a (add_comm n i)
  have hsecond : (a i, a (j + n)) ∈ offsetRelation R n := by
    refine ⟨rotate j a, hshift a ha j, ?_, ?_⟩
    · simpa only [rotate, zero_add] using hij.symm
    · exact congrArg a (add_comm n j)
  exact isLinked_of_fork_of_simple_right hsimple
    (offsetRelation_compatible hclosed n) (offsetRelation_subdirect hshift hfull n)
    hfirst hsecond hfork

end ImpDichotomy.CyclicForks
