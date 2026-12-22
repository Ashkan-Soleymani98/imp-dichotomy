import ImpDichotomy.Algebra.RichQuadrilaterals

/-!
# First-pair symmetry in the rich group construction

Zhuk1501.04597 Claim 6.7.3 follows by projecting the intersection of a
quaternary relation with its first-pair swap. That ternary projection is
totally reflexive. Its fullness is supplied by the concrete property
already produced in the actual power-cardinality branch, not by Rosenberg.
-/

namespace ImpDichotomy.Algebra.OperationClone

variable {D : Type} {k : ℕ}

theorem triple_not_injective_cases {a : Fin 3 → D} (ha : ¬ Function.Injective a) :
    a 0 = a 1 ∨ a 0 = a 2 ∨ a 1 = a 2 := by
  by_contra hnone
  push_neg at hnone
  apply ha
  intro i j hij
  fin_cases i <;> fin_cases j <;> simp_all

theorem powerOperation_quadruple (w : (Fin k → D) → D) (a b c d : Fin k → D) :
    powerOperation w (fun i => ![a i, b i, c i, d i]) = ![w a, w b, w c, w d] := by
  funext i
  fin_cases i <;> rfl

theorem StronglyRich.existsUnique_fourth {Q : Set (Fin 4 → D)}
    (hQ : StronglyRich Q) (a b c : D) : ∃! d : D, ![a, b, c, d] ∈ Q := by
  obtain ⟨d, hd, huniq⟩ := hQ 3 ![a, b, c, c]
  have hupdate (x : D) : Function.update ![a, b, c, c] 3 x = ![a, b, c, x] := by
    funext i
    fin_cases i <;> rfl
  exact ⟨d, by simpa only [hupdate] using hd,
    fun x hx => huniq x (by simpa only [hupdate] using hx)⟩

def firstSwapProjection (Q : Set (Fin 4 → D)) : Set (Fin 3 → D) :=
  {a | ∃ d : D, ![a 0, a 1, a 2, d] ∈ Q ∧ ![a 1, a 0, a 2, d] ∈ Q}

theorem firstSwapProjection_reflexive {Q : Set (Fin 4 → D)} (hQ : StronglyRich Q)
    (hdiag : ∀ a b : D, ![a, b, a, b] ∈ Q)
    (hcross : ∀ a b : D, ![a, b, b, a] ∈ Q) : TotallyReflexive (firstSwapProjection Q) := by
  intro a ha
  rcases triple_not_injective_cases ha with h01 | h02 | h12
  · obtain ⟨d, hd, _⟩ := hQ.existsUnique_fourth (a 0) (a 1) (a 2)
    exact ⟨d, hd, by simpa only [h01] using hd⟩
  · exact ⟨a 1, by simpa only [h02] using hdiag (a 0) (a 1),
      by simpa only [h02] using hcross (a 1) (a 0)⟩
  · exact ⟨a 0, by simpa only [h12] using hcross (a 0) (a 1),
      by simpa only [h12] using hdiag (a 1) (a 0)⟩

theorem firstSwapProjection_closed {w : (Fin k → D) → D}
    {Q : Set (Fin 4 → D)} (hQ : IsSubuniverse (powerOperation w) Q) :
    IsSubuniverse (powerOperation w) (firstSwapProjection Q) := by
  classical
  intro a ha
  choose d hd hd' using ha
  refine ⟨w d, ?_, ?_⟩
  · have hmem := hQ (fun i => ![a i 0, a i 1, a i 2, d i]) hd
    rw [powerOperation_quadruple] at hmem
    exact hmem
  · have hmem := hQ (fun i => ![a i 1, a i 0, a i 2, d i]) hd'
    rw [powerOperation_quadruple] at hmem
    exact hmem

theorem first_pair_swap_of_reflexive_full
    {w : (Fin k → D) → D} {Q : Set (Fin 4 → D)}
    (hrich : StronglyRich Q) (hQ : IsSubuniverse (powerOperation w) Q)
    (hdiag : ∀ a b : D, ![a, b, a, b] ∈ Q)
    (hcross : ∀ a b : D, ![a, b, b, a] ∈ Q)
    (hfull : ∀ S : Set (Fin 3 → D), TotallyReflexive S →
      IsSubuniverse (powerOperation w) S → S = Set.univ)
    {a b c d : D} (habcd : ![a, b, c, d] ∈ Q) : ![b, a, c, d] ∈ Q := by
  have hSfull := hfull (firstSwapProjection Q)
    (firstSwapProjection_reflexive hrich hdiag hcross) (firstSwapProjection_closed hQ)
  have hmem : ![a, b, c] ∈ firstSwapProjection Q := hSfull.symm ▸ Set.mem_univ _
  obtain ⟨d', hd', hswap⟩ := hmem
  have heq : d' = d := (hrich.existsUnique_fourth a b c).unique hd' habcd
  exact heq ▸ hswap

theorem quadrilateral_first_pair_swap {T : Set (Fin 3 → D)}
    {w : (Fin k → D) → D} (hrich : StronglyRich T)
    (hT : IsSubuniverse (powerOperation w) T) (hid : IsIdempotent w)
    (hfull : ∀ S : Set (Fin 3 → D), TotallyReflexive S →
      IsSubuniverse (powerOperation w) S → S = Set.univ)
    {e a b c d : D} (h : quadrilateral T e a b c d) : quadrilateral T e b a c d := by
  exact first_pair_swap_of_reflexive_full (quadrilateral_stronglyRich hrich e)
    (quadrilateral_closed hT hid e) (quadrilateral_diagonal_pair hrich e)
    (quadrilateral_cross_pair hrich e) hfull h

end ImpDichotomy.Algebra.OperationClone
