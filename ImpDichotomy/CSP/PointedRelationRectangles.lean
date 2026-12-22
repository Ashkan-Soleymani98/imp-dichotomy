import ImpDichotomy.CSP.BridgePolynomialMaps

/-!
# A coordinate repair from actual pointed identities

Two existing relation tuples agreeing outside one coordinate, and a
constant tuple, are combined by the actual basic operation.  Pointed
identities at all entries of the first tuple force a new tuple with the
exceptional value in that coordinate and the constant value elsewhere.
This is the tuple calculation proving the exact fork assertions in Zhuk
Lemma 8.18.
-/

namespace ImpDichotomy.CSP.Relations

open Algebra

variable {D X : Type} {k : ℕ} [DecidableEq X] {w : (Fin k → D) → D}

theorem coordinate_repair_of_pointed_identities (hk : 2 ≤ k)
    {R : Set (X → D)} (hR : IsSubuniverse (powerOperation w) R)
    {a b : X → D} (ha : a ∈ R) (hb : b ∈ R) (x : X) (base : D)
    (hbase : a x = base) (hconstant : (fun _ : X => base) ∈ R)
    (hoff : ∀ y, y ≠ x → b y = a y)
    (hpointed : ∀ y : X, ∀ i : Fin k, ∀ z : D, pointed w i (a y) z = z) :
    Function.update (fun _ : X => base) x (b x) ∈ R := by
  let i : Fin k := ⟨0, by omega⟩
  let j : Fin k := ⟨1, by omega⟩
  have hij : i ≠ j := by
    intro heq
    have hv := congrArg Fin.val heq
    simp only [i, j] at hv
    omega
  let f : Fin k → X → D :=
    fun q => if q = i then b else if q = j then (fun _ => base) else a
  have hf : ∀ q, f q ∈ R := by
    intro q
    dsimp only [f]
    split_ifs
    · exact hb
    · exact hconstant
    · exact ha
  have hout : powerOperation w f = Function.update (fun _ : X => base) x (b x) := by
    funext y
    by_cases hy : y = x
    · subst y
      have hargs : (fun q => f q x) = oneException base (b x) i := by
        funext q
        by_cases hqi : q = i
        · simp only [f, if_pos hqi, oneException]
        · by_cases hqj : q = j
          · simp only [f, if_neg hqi, if_pos hqj, oneException]
          · simp only [f, if_neg hqi, if_neg hqj, oneException, hbase]
      change w (fun q => f q x) = _
      rw [hargs, Function.update_self]
      exact hbase ▸ hpointed x i (b x)
    · have hargs : (fun q => f q y) = oneException (a y) base j := by
        funext q
        by_cases hqi : q = i
        · have hqj : q ≠ j := fun h => hij (hqi.symm.trans h)
          simp only [f, if_pos hqi, oneException, if_neg hqj, hoff y hy]
        · by_cases hqj : q = j
          · simp only [f, if_neg hqi, if_pos hqj, oneException]
          · simp only [f, if_neg hqi, if_neg hqj, oneException]
      change w (fun q => f q y) = _
      rw [hargs, Function.update_of_ne hy]
      exact hpointed y j base
  exact hout ▸ hR f hf

end ImpDichotomy.CSP.Relations
