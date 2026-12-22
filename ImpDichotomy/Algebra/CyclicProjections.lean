import ImpDichotomy.Algebra.CyclicForks

/-!
# Prefix projections and extension relations

The algebras `Rₙ` and the subdirect relation `S ≤ Rₙ × A` used in Section 4
of Barto--Kozik. The no-proper-absorber case of linkedness (Claim 4.8) is
proved by prime orbit counting, not assumed as an interface.
-/

namespace ImpDichotomy.CyclicProjections

open Algebra CyclicCriterion CyclicLifting PrimeRotations

variable {D : Type} {k p : ℕ}

def prefixTuple (n : ℕ) (a : ZMod p → D) : Fin n → D := fun i => a (i.val : ZMod p)

def prefixSet (R : Set (ZMod p → D)) (n : ℕ) : Set (Fin n → D) := prefixTuple n '' R

theorem prefixSet_isSubuniverse {t : (Fin k → D) → D}
    {R : Set (ZMod p → D)} (hclosed : ClosedUnder t R) (n : ℕ) :
    IsSubuniverse (powerOperation t) (prefixSet R n) := by
  classical
  intro a ha
  choose v hv hvprefix using ha
  refine ⟨fun i => t (fun j => v j i), hclosed v hv, ?_⟩
  funext i
  exact congrArg t (funext (fun j => congrFun (hvprefix j) i))

def extensionRelation (R : Set (ZMod p → D)) (n : ℕ) : Set (prefixSet R n × D) :=
  {ab | ∃ a ∈ R, prefixTuple n a = ab.1.val ∧ a (n : ZMod p) = ab.2}

theorem extensionRelation_compatible {t : (Fin k → D) → D}
    {R : Set (ZMod p → D)} (hclosed : ClosedUnder t R) (n : ℕ) :
    CompatibleRelation (restrictedOperation (prefixSet_isSubuniverse hclosed n)) t
      (extensionRelation R n) := by
  classical
  intro a b hab
  choose v hv hvprefix hvn using hab
  refine ⟨fun i => t (fun j => v j i), hclosed v hv, ?_, congrArg t (funext hvn)⟩
  funext i
  exact congrArg t (funext (fun j => congrFun (hvprefix j) i))

theorem extensionRelation_subdirect {R : Set (ZMod p → D)}
    (hshift : TranslationInvariant R) (hfull : coordinateProjection R 0 = Set.univ)
    (n : ℕ) : IsSubdirect (extensionRelation R n) := by
  constructor
  · intro a
    obtain ⟨v, hv, hprefix⟩ := a.property
    exact ⟨v (n : ZMod p), v, hv, hprefix, rfl⟩
  · intro b
    have hfulln : coordinateProjection R (n : ZMod p) = Set.univ :=
      (coordinateProjection_eq hshift _ 0).trans hfull
    have hb : b ∈ coordinateProjection R (n : ZMod p) := hfulln.symm ▸ Set.mem_univ b
    obtain ⟨v, hv, hvn⟩ := hb
    exact ⟨⟨prefixTuple n v, v, hv, rfl⟩, v, hv, rfl, hvn⟩

theorem prefix_rotate_one_eq_of_next_eq (n : ℕ) (a b : ZMod p → D)
    (hprefix : prefixTuple n a = prefixTuple n b)
    (hnext : a (n : ZMod p) = b (n : ZMod p)) :
    prefixTuple n (rotate 1 a) = prefixTuple n (rotate 1 b) := by
  funext i
  by_cases hi : i.val + 1 < n
  · have h := congrFun hprefix ⟨i.val + 1, hi⟩
    simpa only [prefixTuple, rotate, Nat.cast_add, Nat.cast_one] using h
  · have heq : i.val + 1 = n := by omega
    have hcast : (i.val : ZMod p) + 1 = (n : ZMod p) := by
      rw [← Nat.cast_one, ← Nat.cast_add, heq]
    simpa only [prefixTuple, rotate, hcast] using hnext

/-- If the next coordinate is determined by the first `n`, cyclicity makes
the entire tuple determined by its first `n` coordinates. -/
theorem prefixTuple_injective_on_of_no_fork [NeZero p]
    {R : Set (ZMod p → D)} (hshift : TranslationInvariant R) (n : ℕ) (hn : 0 < n)
    (hnext : ∀ a ∈ R, ∀ b ∈ R, prefixTuple n a = prefixTuple n b →
      a (n : ZMod p) = b (n : ZMod p))
    {a b : ZMod p → D} (ha : a ∈ R) (hb : b ∈ R)
    (hprefix : prefixTuple n a = prefixTuple n b) : a = b := by
  have hiter (q : ℕ) : prefixTuple n (rotate (q : ZMod p) a) =
      prefixTuple n (rotate (q : ZMod p) b) := by
    induction q with
    | zero => simpa only [Nat.cast_zero, rotate_zero] using hprefix
    | succ q ih =>
      have hs := prefix_rotate_one_eq_of_next_eq n (rotate (q : ZMod p) a)
        (rotate (q : ZMod p) b) ih
        (hnext _ (hshift a ha _) _ (hshift b hb _) ih)
      simpa only [rotate_rotate, Nat.cast_add, Nat.cast_one, add_comm] using hs
  funext i
  have hi := congrFun (hiter i.val) ⟨0, hn⟩
  simpa only [prefixTuple, rotate, Nat.cast_zero, zero_add, ZMod.natCast_zmod_val] using hi

/-- The counting contradiction in Claim 4.8: full prefix projection forces
a fork unless the cyclic relation already contains a constant tuple. -/
theorem exists_prefix_fork [Fintype D] [NeZero p]
    (hp : p.Prime) (hsize : Fintype.card D < p)
    (R : Set (ZMod p → D)) (hne : R.Nonempty) (hshift : TranslationInvariant R)
    (n : ℕ) (hn : 0 < n)
    (hfull : ∀ a : Fin n → D, ∃ v ∈ R, prefixTuple n v = a)
    (hnot : ¬ ∃ b : D, (fun _ : ZMod p => b) ∈ R) :
    ∃ a ∈ R, ∃ b ∈ R, prefixTuple n a = prefixTuple n b ∧
      a (n : ZMod p) ≠ b (n : ZMod p) := by
  classical
  by_contra h
  have hnext (a : ZMod p → D) (ha : a ∈ R) (b : ZMod p → D) (hb : b ∈ R)
      (hprefix : prefixTuple n a = prefixTuple n b) :
      a (n : ZMod p) = b (n : ZMod p) := by
    by_contra hne
    exact h ⟨a, ha, b, hb, hprefix, hne⟩
  let f : R → Fin n → D := fun a => prefixTuple n a.val
  have hf_inj : Function.Injective f := by
    intro a b hab
    exact Subtype.ext (prefixTuple_injective_on_of_no_fork hshift n hn hnext
      a.property b.property hab)
  have hf_surj : Function.Surjective f := by
    intro a
    obtain ⟨v, hv, hprefix⟩ := hfull a
    exact ⟨⟨v, hv⟩, hprefix⟩
  have hcard : Nat.card R = Fintype.card D ^ n := by
    rw [Nat.card_eq_fintype_card, Fintype.card_congr (Equiv.ofBijective f ⟨hf_inj, hf_surj⟩)]
    simp only [Fintype.card_fun, Fintype.card_fin]
  exact hnot (constant_of_card_eq_pow hp hsize R hne hshift n hcard)

theorem coordinateProjection_zero_full_of_prefix_full
    {R : Set (ZMod p → D)} (n : ℕ) (hn : 0 < n)
    (hfull : ∀ a : Fin n → D, ∃ v ∈ R, prefixTuple n v = a) :
    coordinateProjection R 0 = Set.univ := by
  apply Set.Subset.antisymm (Set.subset_univ _)
  intro a ha
  obtain ⟨v, hv, hprefix⟩ := hfull (fun _ => a)
  refine ⟨v, hv, ?_⟩
  simpa only [prefixTuple, Nat.cast_zero] using congrFun hprefix ⟨0, hn⟩

/-- Claim 4.8: in the full-prefix case, the extension relation is linked. -/
theorem extensionRelation_isLinked_of_prefix_full [Fintype D] [NeZero p]
    (hp : p.Prime) (hsize : Fintype.card D < p)
    {t : (Fin k → D) → D} (hsimple : IsSimple t)
    {R : Set (ZMod p → D)} (hne : R.Nonempty)
    (hshift : TranslationInvariant R) (hclosed : ClosedUnder t R)
    (n : ℕ) (hn : 0 < n)
    (hfull : ∀ a : Fin n → D, ∃ v ∈ R, prefixTuple n v = a)
    (hnot : ¬ ∃ b : D, (fun _ : ZMod p => b) ∈ R) :
    IsLinked (extensionRelation R n) := by
  obtain ⟨a, ha, b, hb, hprefix, hfork⟩ :=
    exists_prefix_fork hp hsize R hne hshift n hn hfull hnot
  let x : prefixSet R n := ⟨prefixTuple n a, a, ha, rfl⟩
  have hfirst : (x, a (n : ZMod p)) ∈ extensionRelation R n := ⟨a, ha, rfl, rfl⟩
  have hsecond : (x, b (n : ZMod p)) ∈ extensionRelation R n :=
    ⟨b, hb, hprefix.symm, rfl⟩
  exact isLinked_of_fork_of_simple_right hsimple (extensionRelation_compatible hclosed n)
    (extensionRelation_subdirect hshift (coordinateProjection_zero_full_of_prefix_full n hn hfull) n)
    hfirst hsecond hfork

end ImpDichotomy.CyclicProjections
