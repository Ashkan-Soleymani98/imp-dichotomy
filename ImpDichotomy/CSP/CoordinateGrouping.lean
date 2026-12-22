import ImpDichotomy.CSP.NonlinearCommonForks
import ImpDichotomy.CSP.ReducedCoordinateForks

/-!
# Exact grouping of one coordinate, other free values, and internals

The grouped ternary relation retains ACTUAL original tuple witnesses.
Its ambient and reduced common-witness forks are proved equal to the
actual coordinate forks of the corresponding projections.  These facts
include empty other-free and internal sets, unused original variables,
and empty relations.  No arbitrary tuple assembly or projection law is
supplied as a hypothesis.
-/

namespace ImpDichotomy.CSP.Relations.CoordinateGrouping

open Algebra AlgebraicReductions

variable {X : Type} {A : X → Type} {k : ℕ} [DecidableEq X]

abbrev Other (free : Finset X) (i : free) := {x : X // x ∈ free ∧ x ≠ i.val}
abbrev Internal (free : Finset X) := {x : X // x ∉ free}

def grouped (R : Set (∀ x, A x)) (free : Finset X) (i : free)
    (a : A i.val) (e : ∀ x : Other free i, A x.val) (f : ∀ x : Internal free, A x.val) : Prop :=
  ∃ s ∈ R, s i.val = a ∧ (∀ x : Other free i, s x.val = e x) ∧
    ∀ x : Internal free, s x.val = f x

omit [DecidableEq X] in
theorem closed (w : ∀ x, (Fin k → A x) → A x) {R : Set (∀ x, A x)}
    (hR : IsSubuniverse (productOperation w) R) (free : Finset X) (i : free) :
    ∀ a e f, (∀ q, grouped R free i (a q) (e q) (f q)) →
      grouped R free i (w i.val a)
        (productOperation (fun x : Other free i => w x.val) e)
        (productOperation (fun x : Internal free => w x.val) f) := by
  classical
  intro a e f h
  choose s hs hsi hse hsf using h
  exact ⟨productOperation w s, hR s hs, congrArg (w i.val) (funext hsi),
    fun x => congrArg (w x.val) (funext (fun q => hse q x)),
    fun x => congrArg (w x.val) (funext (fun q => hsf q x))⟩

theorem commonFork_iff (R : Set (∀ x, A x)) (free : Finset X) (i : free) (a b : A i.val) :
    (a, b) ∈ commonWitnessFork (grouped R free i) ↔
      (a, b) ∈ coordinateFork (projectRelation R free) i := by
  constructor
  · rintro ⟨e, f, g, ⟨s, hs, hsi, hse, _⟩, ⟨u, hu, hui, hue, _⟩⟩
    have h : (s i.val, u i.val) ∈ coordinateFork (projectRelation R free) i := by
      apply coordinateFork_of_tuples (R := projectRelation R free)
        (a := restrictTuple free s) (b := restrictTuple free u) ⟨s, hs, rfl⟩ ⟨u, hu, rfl⟩
      intro j hji
      let x : Other free i := ⟨j.val, j.property, fun h => hji (Subtype.ext h)⟩
      exact (hse x).trans (hue x).symm
    simpa only [hsi, hui] using h
  · rintro ⟨t, ⟨s, hs, hst⟩, hti, u, hu, hut⟩
    refine ⟨(fun x : Other free i => s x.val), (fun x : Internal free => s x.val),
      (fun x : Internal free => u x.val), ?_, ?_⟩
    · exact ⟨s, hs, (congrFun hst i).trans hti, fun _ => rfl, fun _ => rfl⟩
    · refine ⟨u, hu, ?_, ?_, fun _ => rfl⟩
      · exact (congrFun hut i).trans (Function.update_self _ _ _)
      · intro x
        have hsub : (⟨x.val, x.property.1⟩ : free) ≠ i :=
          fun h => x.property.2 (congrArg Subtype.val h)
        have h := congrFun hut (⟨x.val, x.property.1⟩ : free)
        rw [Function.update_of_ne hsub] at h
        exact h.trans (congrFun hst ⟨x.val, x.property.1⟩).symm

theorem witness_domains (D : ∀ x, Set (A x)) (free : Finset X) (i : free)
    {s : ∀ x, A x} {a : A i.val} {e : ∀ x : Other free i, A x.val}
    {f : ∀ x : Internal free, A x.val}
    (ha : a ∈ D i.val) (he : e ∈ domainProduct (fun x : Other free i => D x.val))
    (hf : f ∈ domainProduct (fun x : Internal free => D x.val))
    (hsi : s i.val = a) (hse : ∀ x : Other free i, s x.val = e x)
    (hsf : ∀ x : Internal free, s x.val = f x) : ∀ x, s x ∈ D x := by
  intro x
  by_cases hxi : x = i.val
  · subst x
    exact hsi.symm ▸ ha
  · by_cases hx : x ∈ free
    · exact (hse ⟨x, hx, hxi⟩).symm ▸ he ⟨x, hx, hxi⟩
    · exact (hsf ⟨x, hx⟩).symm ▸ hf ⟨x, hx⟩

theorem reducedFork_iff (R : Set (∀ x, A x)) (D : ∀ x, Set (A x))
    (free : Finset X) (i : free) (a b : A i.val) :
    (a, b) ∈ reducedWitnessFork (grouped R free i) (D i.val)
      (domainProduct (fun x : Other free i => D x.val))
      (domainProduct (fun x : Internal free => D x.val)) ↔
      (a, b) ∈ coordinateFork (projectRelation (relationInDomains R D) free) i := by
  rw [← commonFork_iff (relationInDomains R D) free i a b]
  constructor
  · rintro ⟨ha, hb, e, he, f, hf, g, hg, ⟨s, hs, hsi, hse, hsf⟩, ⟨u, hu, hui, hue, hug⟩⟩
    exact ⟨e, f, g, ⟨s, ⟨hs, witness_domains D free i ha he hf hsi hse hsf⟩, hsi, hse, hsf⟩,
      ⟨u, ⟨hu, witness_domains D free i hb he hg hui hue hug⟩, hui, hue, hug⟩⟩
  · rintro ⟨e, f, g, ⟨s, hs, hsi, hse, hsf⟩, ⟨u, hu, hui, hue, hug⟩⟩
    refine ⟨hsi ▸ hs.2 i.val, hui ▸ hu.2 i.val, e, ?_, f, ?_, g, ?_,
      ⟨s, hs.1, hsi, hse, hsf⟩, ⟨u, hu.1, hui, hue, hug⟩⟩
    · intro x
      exact hse x ▸ hs.2 x.val
    · intro x
      exact hsf x ▸ hs.2 x.val
    · intro x
      exact hug x ▸ hu.2 x.val

omit [DecidableEq X] in
theorem reduced_support (R : Set (∀ x, A x)) (D : ∀ x, Set (A x)) (free : Finset X) (i : free)
    (hred : ∀ a ∈ D i.val, ∃ s ∈ relationInDomains R D, s i.val = a) :
    ∀ a ∈ D i.val,
      ∃ e ∈ domainProduct (fun x : Other free i => D x.val),
      ∃ f ∈ domainProduct (fun x : Internal free => D x.val), grouped R free i a e f := by
  intro a ha
  obtain ⟨s, hs, hsi⟩ := hred a ha
  exact ⟨(fun x => s x.val), (fun x => hs.2 x.val),
    (fun x => s x.val), (fun x => hs.2 x.val), s, hs.1, hsi, fun _ => rfl, fun _ => rfl⟩

end ImpDichotomy.CSP.Relations.CoordinateGrouping
