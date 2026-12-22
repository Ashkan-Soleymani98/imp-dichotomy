import ImpDichotomy.Algebra.PolynomialRelations
import ImpDichotomy.Algebra.MinimalAbsorption

/-!
# The four-corner PC contradiction

This is the final essential-relation case of Zhuk Lemma 7.13. The two
input carriers may differ. Two functional output directions and full pair
projections give a compatible square relation on the PC output algebra.
It contains all constant tuples and separates every pair of coordinates,
so the checked PC diagonal-description theorem makes it full. The tuple
with three equal corners and one different corner contradicts functionality.
-/

namespace ImpDichotomy.CSP.AlgebraicReductions

open Algebra

variable {P Q K : Type} {r : ℕ}

def pcSquareRelation (T : Set ((P × Q) × K)) : Set (Fin 4 → K) :=
  {z | ∃ p p' q q', ((p, q), z 0) ∈ T ∧ ((p, q'), z 1) ∈ T ∧
    ((p', q), z 2) ∈ T ∧ ((p', q'), z 3) ∈ T}

theorem pcSquareRelation_closed
    {wP : (Fin r → P) → P} {wQ : (Fin r → Q) → Q} {wK : (Fin r → K) → K}
    {T : Set ((P × Q) × K)} (hT : CompatibleRelation (productOperation wP wQ) wK T) :
    IsSubuniverse (powerOperation wK) (pcSquareRelation T) := by
  classical
  intro z hz
  choose p p' q q' h0 h1 h2 h3 using hz
  exact ⟨wP p, wP p', wQ q, wQ q',
    hT (fun i => (p i, q i)) (fun i => z i 0) h0,
    hT (fun i => (p i, q' i)) (fun i => z i 1) h1,
    hT (fun i => (p' i, q i)) (fun i => z i 2) h2,
    hT (fun i => (p' i, q' i)) (fun i => z i 3) h3⟩

theorem pcSquareRelation_rowswap {T : Set ((P × Q) × K)} {z : Fin 4 → K}
    (hz : z ∈ pcSquareRelation T) : ![z 2, z 3, z 0, z 1] ∈ pcSquareRelation T := by
  obtain ⟨p, p', q, q', h0, h1, h2, h3⟩ := hz
  exact ⟨p', p, q, q', h2, h3, h0, h1⟩

theorem pcSquareRelation_colswap {T : Set ((P × Q) × K)} {z : Fin 4 → K}
    (hz : z ∈ pcSquareRelation T) : ![z 1, z 0, z 3, z 2] ∈ pcSquareRelation T := by
  obtain ⟨p, p', q, q', h0, h1, h2, h3⟩ := hz
  exact ⟨p, p', q', q, h1, h0, h3, h2⟩

theorem pcSquareRelation_first_three [Nonempty P] {T : Set ((P × Q) × K)}
    (hPQ : ∀ p q, ∃ k, ((p, q), k) ∈ T)
    (hPK : ∀ p k, ∃ q, ((p, q), k) ∈ T)
    (hQK : ∀ q k, ∃ p, ((p, q), k) ∈ T) (a b c : K) :
    ∃ d, ![a, b, c, d] ∈ pcSquareRelation T := by
  let p : P := Classical.arbitrary P
  obtain ⟨q, hpqa⟩ := hPK p a
  obtain ⟨q', hpq'b⟩ := hPK p b
  obtain ⟨p', hp'qc⟩ := hQK q c
  obtain ⟨d, hp'q'd⟩ := hPQ p' q'
  exact ⟨d, p, p', q, q', hpqa, hpq'b, hp'qc, hp'q'd⟩

theorem pcSquareRelation_constant [Nonempty P] {T : Set ((P × Q) × K)}
    (hPK : ∀ p k, ∃ q, ((p, q), k) ∈ T) (a : K) :
    (fun _ : Fin 4 => a) ∈ pcSquareRelation T := by
  let p : P := Classical.arbitrary P
  obtain ⟨q, hpq⟩ := hPK p a
  exact ⟨p, p, q, q, hpq, hpq, hpq, hpq⟩

theorem pcSquareRelation_full [Fintype K] [Nontrivial K] [Nonempty P]
    {wP : (Fin r → P) → P} {wQ : (Fin r → Q) → Q} {wK : (Fin r → K) → K}
    (hpc : PolynomiallyComplete wK) {T : Set ((P × Q) × K)}
    (hT : CompatibleRelation (productOperation wP wQ) wK T)
    (hPQ : ∀ p q, ∃ k, ((p, q), k) ∈ T)
    (hPK : ∀ p k, ∃ q, ((p, q), k) ∈ T)
    (hQK : ∀ q k, ∃ p, ((p, q), k) ∈ T) : pcSquareRelation T = Set.univ := by
  classical
  obtain ⟨a, b, hab⟩ := exists_pair_ne K
  obtain ⟨dA, hA⟩ := pcSquareRelation_first_three hPQ hPK hQK a b a
  obtain ⟨dB, hB⟩ := pcSquareRelation_first_three hPQ hPK hQK a a b
  have hC : ![a, a, dB, b] ∈ pcSquareRelation T := by
    simpa using pcSquareRelation_colswap hB
  have hD : ![a, dA, a, b] ∈ pcSquareRelation T := by
    simpa using pcSquareRelation_rowswap hA
  have hseparated : ∀ i j : Fin 4, (∀ z ∈ pcSquareRelation T, z i = z j) → i = j := by
    intro i j hij
    fin_cases i <;> fin_cases j
    all_goals first | rfl | skip
    all_goals exfalso
    all_goals first
      | exact hab (by simpa using hij _ hA)
      | exact hab (by simpa using (hij _ hA).symm)
      | exact hab (by simpa using hij _ hB)
      | exact hab (by simpa using (hij _ hB).symm)
      | exact hab (by simpa using hij _ hC)
      | exact hab (by simpa using (hij _ hC).symm)
      | exact hab (by simpa using hij _ hD)
      | exact hab (by simpa using (hij _ hD).symm)
  apply Set.eq_univ_of_forall
  intro z
  apply (hpc.relation_mem_iff_equalities (pcSquareRelation_closed hT)
    (pcSquareRelation_constant hPK) z).mpr
  intro i j hij
  exact congrArg z (hseparated i j hij)

/-- The fully explicit PC square obstruction. -/
theorem false_of_pc_square_functional [Fintype K] [Nontrivial K] [Nonempty P]
    {wP : (Fin r → P) → P} {wQ : (Fin r → Q) → Q} {wK : (Fin r → K) → K}
    (hpc : PolynomiallyComplete wK) {T : Set ((P × Q) × K)}
    (hT : CompatibleRelation (productOperation wP wQ) wK T)
    (hPQ : ∀ p q, ∃ k, ((p, q), k) ∈ T)
    (hPK : ∀ p k, ∃ q, ((p, q), k) ∈ T)
    (hQK : ∀ q k, ∃ p, ((p, q), k) ∈ T)
    (hQfunctional : ∀ p q q' k, ((p, q), k) ∈ T → ((p, q'), k) ∈ T → q = q')
    (hKfunctional : ∀ p q k k', ((p, q), k) ∈ T → ((p, q), k') ∈ T → k = k') : False := by
  classical
  obtain ⟨a, b, hab⟩ := exists_pair_ne K
  have hfull := pcSquareRelation_full hpc hT hPQ hPK hQK
  have hbad : ![a, a, a, b] ∈ pcSquareRelation T := hfull.symm ▸ Set.mem_univ _
  obtain ⟨p, p', q, q', h0, h1, h2, h3⟩ := hbad
  have hqq : q = q' := hQfunctional p q q' a h0 h1
  subst q'
  exact hab (hKfunctional p' q a b h2 h3)

end ImpDichotomy.CSP.AlgebraicReductions
