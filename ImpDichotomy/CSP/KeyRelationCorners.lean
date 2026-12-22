import ImpDichotomy.CSP.EndpointBridges

/-!
# Two actual repairs of one key tuple

The two distinct coordinate failures from source 8.23 are transported by
actual unary vector-functions to the SAME key tuple.  Their two images
are genuine tuples in the relation, with all other coordinates unchanged.
-/

namespace ImpDichotomy.CSP.Relations

variable {I : Type} {A : I → Type} [DecidableEq I]

theorem IsKeyTuple.repair_at {R : Set (∀ i, A i)} {β : ∀ i, A i}
    (hkey : IsKeyTuple R β) (i : I) {a : ∀ i, A i} (ha : a ∈ R) {b : A i}
    (hb : Function.update a i b ∉ R) :
    ∃ c : A i, Function.update β i c ∈ R := by
  obtain ⟨f, hf, heq⟩ := hkey.2 (Function.update a i b) hb
  refine ⟨f i (a i), ?_⟩
  have ha' := hf a ha
  have hrestore : Function.update β i (f i (a i)) = applyVector f a := by
    rw [← heq, applyVector_update, Function.update_idem]
    exact Function.update_eq_self _ _
  rwa [hrestore]

theorem IsKey.common_two_repairs {R : Set (∀ i, A i)} (hkey : IsKey R)
    (i j : I) {a b : ∀ i, A i} (ha : a ∈ R) (hb : b ∈ R)
    {a' : A i} {b' : A j} (ha' : Function.update a i a' ∉ R)
    (hb' : Function.update b j b' ∉ R) :
    ∃ β : ∀ i, A i, β ∉ R ∧ ∃ c : A i, ∃ d : A j,
      Function.update β i c ∈ R ∧ Function.update β j d ∈ R := by
  obtain ⟨β, hβ⟩ := hkey
  obtain ⟨c, hc⟩ := hβ.repair_at i ha ha'
  obtain ⟨d, hd⟩ := hβ.repair_at j hb hb'
  exact ⟨β, hβ.1, c, d, hc, hd⟩

end ImpDichotomy.CSP.Relations
