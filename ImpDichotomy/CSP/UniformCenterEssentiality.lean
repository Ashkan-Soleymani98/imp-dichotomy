import ImpDichotomy.CSP.CenterEssentiality
import ImpDichotomy.CSP.CenterAbsorption

/-!
# A uniform center has no essential relation of arity at least three

This is the uniform-center instance of Zhuk Corollary 7.10.3, sufficient
for the repeated copies of one domain in the central next-reduction proof.
Choose two actual coordinates as endpoints and retain every remaining
coordinate as a nonempty tail. The compatible relation is reindexed
bijectively, with explicit tuple reconstruction, before applying the
proved doubling/absorption contradiction.
-/

namespace ImpDichotomy.CSP.AlgebraicReductions

open Algebra

variable {D I : Type} [DecidableEq I] {r : ℕ}

abbrev MiddleIndex (first last : I) := {i : I // i ≠ first ∧ i ≠ last}

def endRow (first last : I) (a : D) (tail : MiddleIndex first last → D) (z : D) : I → D :=
  fun i => if hfirst : i = first then a else if hlast : i = last then z
    else tail ⟨i, hfirst, hlast⟩

@[simp] theorem endRow_first (first last : I) (a : D)
    (tail : MiddleIndex first last → D) (z : D) : endRow first last a tail z first = a := by
  simp [endRow]

@[simp] theorem endRow_last {first last : I} (hfl : first ≠ last) (a : D)
    (tail : MiddleIndex first last → D) (z : D) : endRow first last a tail z last = z := by
  simp [endRow, hfl.symm]

@[simp] theorem endRow_middle (first last : I) (a : D)
    (tail : MiddleIndex first last → D) (z : D) (j : MiddleIndex first last) :
    endRow first last a tail z j.val = tail j := by
  simp [endRow, j.property.1, j.property.2]

theorem endRow_eta (first last : I) (row : I → D) :
    endRow first last (row first) (fun j => row j.val) (row last) = row := by
  funext i
  by_cases hi : i = first
  · subst i
    simp
  · by_cases hj : i = last
    · subst i
      simp [endRow, hi]
    · simp [endRow, hi, hj]

def endReindex (first last : I) (R : Set (I → D)) :
    Set ((D × (MiddleIndex first last → D)) × D) :=
  {p | endRow first last p.1.1 p.1.2 p.2 ∈ R}

theorem endReindex_compatible {w : (Fin r → D) → D} (first last : I)
    {R : Set (I → D)} (hR : IsSubuniverse (powerOperation w) R) :
    CompatibleRelation (productOperation w (powerOperation w)) w (endReindex first last R) := by
  intro a b hab
  have h := hR (fun j => endRow first last (a j).1 (a j).2 (b j)) hab
  have heq : endRow first last (w (fun j => (a j).1))
      (powerOperation w (fun j => (a j).2)) (w b) =
      powerOperation w (fun j => endRow first last (a j).1 (a j).2 (b j)) := by
    funext i
    by_cases hi : i = first
    · subst i
      simp only [endRow_first, powerOperation]
    · by_cases hj : i = last
      · subst i
        simp [endRow, hi, powerOperation]
      · simp only [endRow, dif_neg hi, dif_neg hj, powerOperation]
  change endRow first last (w (fun j => (a j).1))
    (powerOperation w (fun j => (a j).2)) (w b) ∈ R
  exact heq.symm ▸ h

theorem RelativeEssential.endReindex {B : Set D} {R : Set (I → D)}
    (hE : RelativeEssential B R) {first last : I} (hfl : first ≠ last) :
    EndEssential B B B (endReindex first last R) := by
  constructor
  · intro p hp z hz hrow
    apply hE.no_full _ hrow
    intro i
    by_cases hi : i = first
    · subst i
      exact (endRow_first first last p.1 p.2 z).symm ▸ hp.1
    · by_cases hj : i = last
      · subst i
        simpa only [endRow, dif_neg hi, dif_pos rfl] using hz
      · exact (endRow_middle first last p.1 p.2 z ⟨i, hi, hj⟩).symm ▸ hp.2 ⟨i, hi, hj⟩
  · obtain ⟨row, hrow, hB⟩ := hE.witness last
    refine ⟨(row first, fun j => row j.val), ⟨hB first hfl, ?_⟩, row last, ?_⟩
    · exact fun j => hB j.val j.property.2
    · change endRow first last (row first) (fun j => row j.val) (row last) ∈ R
      rw [endRow_eta]
      exact hrow
  · intro j
    cases j with
    | none =>
        obtain ⟨row, hrow, hB⟩ := hE.witness first
        refine ⟨(row first, fun j => row j.val), (fun j => hB j.val j.property.1),
          row last, hB last hfl.symm, ?_⟩
        change endRow first last (row first) (fun j => row j.val) (row last) ∈ R
        rw [endRow_eta]
        exact hrow
    | some j =>
        obtain ⟨row, hrow, hB⟩ := hE.witness j.val
        refine ⟨(row first, fun k => row k.val),
          ⟨hB first j.property.1.symm, ?_⟩, row last, hB last j.property.2.symm, ?_⟩
        · intro k hkj
          exact hB k.val (fun heq => hkj (Subtype.ext heq))
        · change endRow first last (row first) (fun j => row j.val) (row last) ∈ R
          rw [endRow_eta]
          exact hrow

/-- No subdirectness premise is needed. Every invariant relation with
the literal all-but-one center witnesses has arity at most two. -/
theorem IsCenter.no_relativeEssential_of_card_ge_three [Finite D] [Fintype I]
    {w : (Fin r → D) → D} (hr : 2 ≤ r) {B : Set D} (hB : IsCenter w B)
    {R : Set (I → D)} (hR : IsSubuniverse (powerOperation w) R)
    (hE : RelativeEssential B R) (hcard : 3 ≤ Fintype.card I) : False := by
  classical
  have hle : Fintype.card (Fin 3) ≤ Fintype.card I := by simpa using hcard
  let e : Fin 3 ↪ I := Classical.choice (Function.Embedding.nonempty_of_card_le hle)
  have hfl : e 0 ≠ e 1 := fun heq => (by decide : (0 : Fin 3) ≠ 1) (e.injective heq)
  letI : Nonempty (MiddleIndex (e 0) (e 1)) := ⟨⟨e 2,
    (fun heq => (by decide : (2 : Fin 3) ≠ 0) (e.injective heq)),
    (fun heq => (by decide : (2 : Fin 3) ≠ 1) (e.injective heq))⟩⟩
  exact false_of_centers_absorbing_endEssential (endReindex_compatible (e 0) (e 1) hR)
    (hE.endReindex hfl) hB hB (hB.absorbs hr)

end ImpDichotomy.CSP.AlgebraicReductions
