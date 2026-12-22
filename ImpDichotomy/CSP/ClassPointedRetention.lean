import ImpDichotomy.CSP.CongruenceClassPrimeCertificates
import ImpDichotomy.CSP.PrimeExceptionMaps
import ImpDichotomy.CSP.BridgePolynomialMaps
import ImpDichotomy.CSP.MinimalPolynomialRetracts

/-!
# Pointed maps retain an actual bridge-projection difference

The class prime certificate is constructed, not supplied.  Its unchanged
prime coordinate prevents collapse of a selected left pair.  Matching in
the original bridge transfers this to a noncongruence right pair.  A
congruent change of the pointed base preserves that noncollapse.  This is
the local retention argument needed for the minimal-retract step in Zhuk
Lemma 8.18.
-/

namespace ImpDichotomy.CSP.Relations

open Algebra

variable {D : Type} {k : ℕ} {w : (Fin k → D) → D}

theorem pointed_restricted_val {A : Set D} (hA : IsSubuniverse w A)
    (i : Fin k) (base a : A) :
    (pointed (restrictedOperation hA) i base a).val = pointed w i base.val a.val := by
  change w (fun j => (oneException base a i j).val) = w (oneException base.val a.val i)
  congr 1
  funext j
  by_cases hj : j = i <;> simp only [oneException, hj, if_true, if_false]

theorem pointed_base_congruent (c : OperationCongruence w) (i : Fin k)
    {base base' : D} (hbase : c.setoid.r base base') (a : D) :
    c.setoid.r (pointed w i base a) (pointed w i base' a) := by
  apply c.compatible
  intro j
  by_cases hj : j = i
  · simpa only [oneException, if_pos hj] using c.setoid.refl a
  · simpa only [oneException, if_neg hj] using hbase

/-- All hypotheses refer to the actual original bridge and one actual
closed class; no local prime certificate or noncollapse map is assumed. -/
theorem IsBridge.pointed_carries_right_difference [Finite D]
    (hw : IsSpecialWeakNearUnanimity w) (hk : 2 ≤ k)
    {c d : OperationCongruence w} {B : Set ((D × D) × (D × D))}
    (hB : IsBridge c d B) (href : BridgeReflexive B)
    (hdiag : congruencePairs d ⊆ bridgeDiagonal B)
    {A : Set D} (hA : IsSubuniverse w A)
    (hclass : ∀ a b : A, d.setoid.r a.val b.val)
    (hdiff : ∃ a b : A, (a.val, b.val) ∈ Prod.fst '' B ∧ ¬c.setoid.r a.val b.val)
    (i : Fin k) (base : D) (hbase : ∃ a : A, d.setoid.r a.val base) :
    CarriesDifference (congruencePairs d) (Prod.snd '' B) (pointed w i base) := by
  obtain ⟨a₀, ha₀⟩ := hbase
  obtain ⟨ω, hωin, hω, ⟨C⟩⟩ :=
    exists_class_prime_certificate hw hk hB href hdiag hA hclass hdiff
  obtain ⟨p, hp, hpnot⟩ := Set.exists_of_ssubset hω.strict
  have hnot := C.pointed_not_congruent hω.strict.le i a₀ hp hpnot
  change ¬c.setoid.r (pointed (restrictedOperation hA) i a₀ p.1).val
    (pointed (restrictedOperation hA) i a₀ p.2).val at hnot
  rw [pointed_restricted_val, pointed_restricted_val] at hnot
  obtain ⟨q, hpq⟩ := mem_leftProjection_iff.mp (hωin hp)
  have hpoint := (isUnaryPolynomial_pointed w i a₀.val).bridge_mem hB href hpq
  have hnotRight : ¬d.setoid.r (pointed w i a₀.val q.1) (pointed w i a₀.val q.2) := by
    intro hd
    exact hnot ((hB.matching _ _ _ _ hpoint).mpr hd)
  have hpointBase := (isUnaryPolynomial_pointed w i base).bridge_mem hB href hpq
  refine ⟨pointed w i base q.1, pointed w i base q.2, ⟨q.1, rfl⟩, ⟨q.2, rfl⟩,
    ⟨_, hpointBase, rfl⟩, ?_⟩
  intro hcollapsed
  exact hnotRight (d.setoid.trans (pointed_base_congruent d i ha₀ q.1)
    (d.setoid.trans hcollapsed (d.setoid.symm (pointed_base_congruent d i ha₀ q.2))))

end ImpDichotomy.CSP.Relations
