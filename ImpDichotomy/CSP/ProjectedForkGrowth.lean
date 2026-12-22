import ImpDichotomy.CSP.EndpointBridges

/-!
# Coordinate-fork growth after a proper endpoint projection

This completes the second assertion of Zhuk Lemma 8.10 and the fork
assertions in Lemma 8.21(1): with an internal third coordinate, the binary
endpoint projection strictly enlarges the fork; when there are only the
two endpoint coordinates, the fork is unchanged.
-/

namespace ImpDichotomy.CSP.Relations

open Algebra

variable {D E : Type}

def binaryLeftFork (P : Set (D × E)) : Set (D × D) :=
  {p | ∃ b : E, (p.1, b) ∈ P ∧ (p.2, b) ∈ P}

def binaryRightFork (P : Set (D × E)) : Set (E × E) :=
  binaryLeftFork (flipRelation P)

variable {I : Type} {A : I → Type} {k : ℕ} [DecidableEq I]

omit [DecidableEq I] in
theorem binaryProjection_flip (R : Set (∀ i, A i)) (i j : I) :
    binaryProjection R j i = flipRelation (binaryProjection R i j) := by
  ext p
  constructor
  · rintro ⟨a, ha, haj, hai⟩
    exact ⟨a, ha, hai, haj⟩
  · rintro ⟨a, ha, hai, haj⟩
    exact ⟨a, ha, haj, hai⟩

theorem coordinateFork_subset_binaryLeftFork {R : Set (∀ i, A i)}
    {i j : I} (hij : i ≠ j) : coordinateFork R i ⊆ binaryLeftFork (binaryProjection R i j) := by
  rintro ⟨a, b⟩ ⟨u, hu, hui, hv⟩
  exact ⟨u j, ⟨u, hu, hui, rfl⟩,
    ⟨Function.update u i b, hv, Function.update_self _ _ _, Function.update_of_ne hij.symm _ _⟩⟩

/-- With no internal coordinates, taking the binary projection preserves
the endpoint fork exactly. -/
theorem coordinateFork_eq_binaryLeftFork {R : Set (∀ i, A i)}
    {i j : I} (hij : i ≠ j) (hcover : ∀ q : I, q = i ∨ q = j) :
    coordinateFork R i = binaryLeftFork (binaryProjection R i j) := by
  apply Set.Subset.antisymm (coordinateFork_subset_binaryLeftFork hij)
  rintro ⟨a, b⟩ ⟨c, ⟨u, hu, hui, huj⟩, ⟨v, hv, hvi, hvj⟩⟩
  refine ⟨u, hu, hui, ?_⟩
  have heq : Function.update u i b = v := by
    funext q
    rcases hcover q with rfl | rfl
    · exact (Function.update_self _ _ _).trans hvi.symm
    · exact (Function.update_of_ne hij.symm _ _).trans (huj.trans hvj.symm)
  exact heq.symm ▸ hv

/-- Lemma 8.10, second assertion: an actual third coordinate supplies the
second repair with both endpoint values unchanged. -/
theorem IsCritical.coordinateFork_ssubset_binaryLeftFork [Finite (∀ i, A i)]
    {w : ∀ i, (Fin k → A i) → A i} {R : Set (∀ i, A i)}
    (hR : IsCritical w R) {i j l : I} (hij : i ≠ j) (hil : i ≠ l) (hjl : j ≠ l)
    (hrect : RectangularAt R i) :
    coordinateFork R i ⊂ binaryLeftFork (binaryProjection R i j) := by
  obtain ⟨a, ha, hrepairs⟩ := isEssential_iff_exists_essentialTuple.mp hR.isEssential
  obtain ⟨b, hb⟩ := hrepairs i
  obtain ⟨c, hc⟩ := hrepairs l
  have hmem : (a i, b) ∈ binaryLeftFork (binaryProjection R i j) := by
    refine ⟨a j, ⟨Function.update a l c, hc, Function.update_of_ne hil _ _,
      Function.update_of_ne hjl _ _⟩, ⟨Function.update a i b, hb,
      Function.update_self _ _ _, Function.update_of_ne hij.symm _ _⟩⟩
  have hnot : (a i, b) ∉ coordinateFork R i := by
    intro hf
    have hback := hrect (Function.update a i b) hb (a i) (by
      simpa only [Function.update_self] using coordinateFork_symm hf)
    rw [Function.update_idem, Function.update_eq_self] at hback
    exact ha hback
  exact Set.ssubset_iff_subset_ne.mpr ⟨coordinateFork_subset_binaryLeftFork hij,
    fun heq => hnot ((Eq.to_iff (congrArg (fun T => (a i, b) ∈ T) heq)).mpr hmem)⟩

theorem coordinateFork_eq_binaryRightFork {R : Set (∀ i, A i)}
    {i j : I} (hij : i ≠ j) (hcover : ∀ q : I, q = i ∨ q = j) :
    coordinateFork R j = binaryRightFork (binaryProjection R i j) := by
  rw [binaryRightFork, ← binaryProjection_flip]
  exact coordinateFork_eq_binaryLeftFork hij.symm (fun q => (hcover q).symm)

theorem IsCritical.coordinateFork_ssubset_binaryRightFork [Finite (∀ i, A i)]
    {w : ∀ i, (Fin k → A i) → A i} {R : Set (∀ i, A i)}
    (hR : IsCritical w R) {i j l : I} (hij : i ≠ j) (hil : i ≠ l) (hjl : j ≠ l)
    (hrect : RectangularAt R j) :
    coordinateFork R j ⊂ binaryRightFork (binaryProjection R i j) := by
  rw [binaryRightFork, ← binaryProjection_flip]
  exact hR.coordinateFork_ssubset_binaryLeftFork hij.symm hjl hil hrect

end ImpDichotomy.CSP.Relations
