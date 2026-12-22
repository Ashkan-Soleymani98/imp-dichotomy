import ImpDichotomy.Algebra.StronglyRichTernary
import ImpDichotomy.Algebra.OperationAutomorphisms

/-!
# Rich translations are transitive operation automorphisms

Zhuk1501.04597 Lemma 6.1. Fixing the middle coordinate of a strongly rich
ternary relation gives a bijection from its first coordinate to its last.
Idempotence and relation preservation make that bijection commute with the
basic operation. Comparing two sections gives an actual automorphism taking
any specified carrier element to any other.
-/

namespace ImpDichotomy.Algebra.OperationClone

variable {D : Type} {k : ℕ} {T : Set (Fin 3 → D)}

noncomputable def richRightSection (hT : StronglyRich T) (u : D) : D ≃ D := by
  classical
  let f : D → D := fun x => Classical.choose (hT.existsUnique_right x u)
  have hspec (x : D) : ![x, u, f x] ∈ T := (Classical.choose_spec (hT.existsUnique_right x u)).1
  refine Equiv.ofBijective f ⟨?_, ?_⟩
  · intro a b hab
    apply hT.left_unique (hspec a)
    exact hab.symm ▸ hspec b
  · intro z
    obtain ⟨x, hx, _⟩ := hT.existsUnique_left u z
    exact ⟨x, hT.right_unique (hspec x) hx⟩

theorem richRightSection_spec (hT : StronglyRich T) (u x : D) :
    ![x, u, richRightSection hT u x] ∈ T :=
  (Classical.choose_spec (hT.existsUnique_right x u)).1

theorem richRightSection_automorphism (hT : StronglyRich T)
    {w : (Fin k → D) → D} (hid : IsIdempotent w)
    (hclosed : IsSubuniverse (powerOperation w) T) (u : D) :
    IsOperationAutomorphism w (richRightSection hT u) := by
  intro a
  have hmem := hclosed (fun i => ![a i, u, richRightSection hT u (a i)])
    (fun i => richRightSection_spec hT u (a i))
  rw [powerOperation_triple, hid u] at hmem
  exact hT.right_unique (richRightSection_spec hT u (w a)) hmem

theorem rich_transitive_automorphisms (hT : StronglyRich T)
    {w : (Fin k → D) → D} (hid : IsIdempotent w)
    (hclosed : IsSubuniverse (powerOperation w) T) :
    ∀ a b : D, ∃ e : Equiv.Perm D, IsOperationAutomorphism w e ∧ e a = b := by
  intro a b
  let z := richRightSection hT a a
  obtain ⟨v, hv, _⟩ := hT.existsUnique_middle b z
  let e := (richRightSection hT a).trans (richRightSection hT v).symm
  refine ⟨e, (richRightSection_automorphism hT hid hclosed a).trans
    (richRightSection_automorphism hT hid hclosed v).symm, ?_⟩
  apply (richRightSection hT v).injective
  change richRightSection hT v ((richRightSection hT v).symm z) = richRightSection hT v b
  rw [Equiv.apply_symm_apply]
  exact (hT.right_unique (richRightSection_spec hT v b) hv).symm

end ImpDichotomy.Algebra.OperationClone
