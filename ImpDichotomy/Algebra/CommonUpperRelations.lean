import ImpDichotomy.Algebra.HomogeneousReplacement

/-!
# Common-upper-bound relations

The relations C_n in Pinsker math/0211420, Lemma 2.1.36, without assuming
an order. They record an actual common successor under a binary relation.
Their symmetry, preservation, and repeated-coordinate propagation are
proved directly.
-/

namespace ImpDichotomy.Algebra.OperationClone

variable {D X Y : Type} {n : ℕ}

def commonUpper (R : Set (Fin 2 → D)) (X : Type) : Set (X → D) :=
  {a | ∃ b : D, ∀ x, ![a x, b] ∈ R}

theorem commonUpper_coordinate_map {R : Set (Fin 2 → D)}
    {a : X → D} (ha : a ∈ commonUpper R X) (e : Y → X) :
    (fun y => a (e y)) ∈ commonUpper R Y := by
  obtain ⟨b, hb⟩ := ha
  exact ⟨b, fun y => hb (e y)⟩

theorem commonUpper_symmetric (R : Set (Fin 2 → D)) (n : ℕ) :
    TotallySymmetric (commonUpper R (Fin n)) :=
  fun _ ha e => commonUpper_coordinate_map ha e

theorem commonUpper_closed {k : ℕ} {w : (Fin k → D) → D}
    {R : Set (Fin 2 → D)} (hR : IsSubuniverse (powerOperation w) R) (X : Type) :
    IsSubuniverse (powerOperation w) (commonUpper R X) := by
  classical
  intro a ha
  choose b hb using ha
  refine ⟨w b, ?_⟩
  intro x
  have hmem := hR (fun i => ![a i x, b i]) (fun i => hb i x)
  change ![w (fun i => a i x), w b] ∈ R
  convert hmem using 1
  funext q
  fin_cases q <;> rfl

theorem commonUpper_unary_full {R : Set (Fin 2 → D)}
    (hdiag : ∀ d : D, ![d, d] ∈ R) : commonUpper R (Fin 1) = Set.univ := by
  apply Set.Subset.antisymm (Set.subset_univ _)
  intro a _
  refine ⟨a 0, ?_⟩
  intro x
  fin_cases x
  exact hdiag _

theorem commonUpper_reflexive_of_previous_full
    {R : Set (Fin 2 → D)}
    (hfull : commonUpper R (Fin n) = Set.univ) :
    TotallyReflexive (commonUpper R (Fin (n + 1))) := by
  intro a ha
  obtain ⟨b, e, heq⟩ := noninjective_tuple_factor ha
  have hb : b ∈ commonUpper R (Fin n) := hfull.symm ▸ Set.mem_univ _
  exact heq.symm ▸ commonUpper_coordinate_map hb e

theorem subset_commonUpper_binary {R : Set (Fin 2 → D)}
    (hdiag : ∀ d : D, ![d, d] ∈ R) : R ⊆ commonUpper R (Fin 2) := by
  intro a ha
  refine ⟨a 1, ?_⟩
  intro x
  fin_cases x
  · have heq : ![a 0, a 1] = a := by funext q; fin_cases q <;> rfl
    exact heq.symm ▸ ha
  · exact hdiag _

theorem exists_greatest_of_commonUpper_full [Fintype D]
    {R : Set (Fin 2 → D)}
    (hfull : commonUpper R (Fin (Fintype.card D)) = Set.univ) :
    ∃ b : D, ∀ d : D, ![d, b] ∈ R := by
  have hmem : ((Fintype.equivFin D).symm : Fin (Fintype.card D) → D) ∈
      commonUpper R (Fin (Fintype.card D)) :=
    hfull.symm ▸ Set.mem_univ _
  have hout := commonUpper_coordinate_map hmem (Fintype.equivFin D)
  simpa only [Equiv.symm_apply_apply] using hout

end ImpDichotomy.Algebra.OperationClone
