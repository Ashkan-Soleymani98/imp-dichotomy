import ImpDichotomy.Algebra.HomogeneousReplacement

/-! Common fixed tails of a relation, used in Pinsker Lemma 2.1.43. -/

namespace ImpDichotomy.Algebra.OperationClone

variable {D X Y : Type} {r n k : ℕ}

def commonTail (R : Set (Fin (r + 1) → D)) (X : Type) : Set (X → D) :=
  {a | ∃ tail : Fin r → D, ∀ x, Fin.cons (a x) tail ∈ R}

theorem commonTail_coordinate_map {R : Set (Fin (r + 1) → D)}
    {a : X → D} (ha : a ∈ commonTail R X) (e : Y → X) :
    (fun y => a (e y)) ∈ commonTail R Y := by
  obtain ⟨tail, htail⟩ := ha
  exact ⟨tail, fun y => htail (e y)⟩

theorem commonTail_symmetric (R : Set (Fin (r + 1) → D)) (n : ℕ) :
    TotallySymmetric (commonTail R (Fin n)) :=
  fun _ ha e => commonTail_coordinate_map ha e

theorem commonTail_closed {w : (Fin k → D) → D}
    {R : Set (Fin (r + 1) → D)} (hR : IsSubuniverse (powerOperation w) R) (X : Type) :
    IsSubuniverse (powerOperation w) (commonTail R X) := by
  classical
  intro a ha
  choose tail htail using ha
  refine ⟨powerOperation w tail, ?_⟩
  intro x
  have hmem := hR (fun i => Fin.cons (a i x) (tail i)) (fun i => htail i x)
  change Fin.cons (w (fun i => a i x)) (powerOperation w tail) ∈ R
  convert hmem using 1
  funext q
  refine Fin.cases ?_ (fun q => ?_) q <;> rfl

theorem commonTail_unary_full {R : Set (Fin (r + 1) → D)}
    (hdiag : ∀ d : D, (fun _ : Fin (r + 1) => d) ∈ R) : commonTail R (Fin 1) = Set.univ := by
  apply Set.Subset.antisymm (Set.subset_univ _)
  intro a _
  refine ⟨fun _ => a 0, ?_⟩
  intro x
  fin_cases x
  have heq : Fin.cons (a 0) (fun _ : Fin r => a 0) = fun _ : Fin (r + 1) => a 0 := by
    funext q
    refine Fin.cases ?_ (fun q => ?_) q <;> rfl
  exact heq.symm ▸ hdiag _

theorem commonTail_reflexive_of_previous_full
    {R : Set (Fin (r + 1) → D)}
    (hfull : commonTail R (Fin n) = Set.univ) :
    TotallyReflexive (commonTail R (Fin (n + 1))) := by
  intro a ha
  obtain ⟨b, e, heq⟩ := noninjective_tuple_factor ha
  have hb : b ∈ commonTail R (Fin n) := hfull.symm ▸ Set.mem_univ _
  exact heq.symm ▸ commonTail_coordinate_map hb e

theorem exists_commonTail_of_full [Fintype D]
    {R : Set (Fin (r + 1) → D)}
    (hfull : commonTail R (Fin (Fintype.card D)) = Set.univ) :
    ∃ tail : Fin r → D, ∀ d : D, Fin.cons d tail ∈ R := by
  have hmem : ((Fintype.equivFin D).symm : Fin (Fintype.card D) → D) ∈
      commonTail R (Fin (Fintype.card D)) := hfull.symm ▸ Set.mem_univ _
  have hout := commonTail_coordinate_map hmem (Fintype.equivFin D)
  simpa only [Equiv.symm_apply_apply] using hout

end ImpDichotomy.Algebra.OperationClone
