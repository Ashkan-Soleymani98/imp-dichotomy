import ImpDichotomy.Algebra.PolynomialInvariants
import ImpDichotomy.Algebra.WNUTransport

/-!
# Slices of strongly rich relations

Fixing trailing coordinates leaves a strongly rich prefix relation.
An idempotent operation preserves constant-coordinate slices. Thus an
arity≥3 strongly rich invariant supplies the ternary quasigroup relation
used to begin the group construction of Zhuk1501.04597 Theorem 6.7.
-/

namespace ImpDichotomy.Algebra.OperationClone

variable {D : Type} {m n k : ℕ}

theorem update_append_left (a : Fin n → D) (tail : Fin m → D) (j : Fin n) (b : D) :
    Function.update (Fin.append a tail) (Fin.castAdd m j) b =
      Fin.append (Function.update a j b) tail := by
  funext i
  refine Fin.addCases (fun q => ?_) (fun q => ?_) i
  · simp only [Function.update_apply, Fin.append_left, Fin.castAdd_inj]
  · have hne : Fin.natAdd n q ≠ Fin.castAdd m j := by
      intro heq
      have hval := congrArg Fin.val heq
      change n + q.val = j.val at hval
      omega
    rw [Function.update_of_ne hne, Fin.append_right, Fin.append_right]

def prefixSlice (R : Set (Fin (n + m) → D)) (tail : Fin m → D) : Set (Fin n → D) :=
  {a | Fin.append a tail ∈ R}

theorem StronglyRich.prefixSlice {R : Set (Fin (n + m) → D)}
    (hR : StronglyRich R) (tail : Fin m → D) : StronglyRich (prefixSlice R tail) := by
  intro j a
  obtain ⟨b, hb, hunique⟩ := hR (Fin.castAdd m j) (Fin.append a tail)
  refine ⟨b, ?_, ?_⟩
  · change Fin.append (Function.update a j b) tail ∈ R
    rwa [update_append_left] at hb
  · intro c hc
    apply hunique c
    rw [update_append_left]
    exact hc

theorem prefixSlice_closed {R : Set (Fin (n + m) → D)}
    {w : (Fin k → D) → D} (hR : IsSubuniverse (powerOperation w) R)
    (hid : IsIdempotent w) (d : D) :
    IsSubuniverse (powerOperation w) (prefixSlice R (fun _ : Fin m => d)) := by
  intro a ha
  have hmem := hR (fun j => Fin.append (a j) (fun _ => d)) ha
  have heq : powerOperation w (fun j => Fin.append (a j) (fun _ : Fin m => d)) =
      Fin.append (powerOperation w a) (fun _ : Fin m => d) := by
    funext i
    refine Fin.addCases (fun q => ?_) (fun q => ?_) i
    · change w (fun j => Fin.append (a j) (fun _ : Fin m => d) (Fin.castAdd m q)) =
        Fin.append (powerOperation w a) (fun _ : Fin m => d) (Fin.castAdd m q)
      simp only [Fin.append_left]
      rfl
    · change w (fun j => Fin.append (a j) (fun _ : Fin m => d) (Fin.natAdd n q)) =
        Fin.append (powerOperation w a) (fun _ : Fin m => d) (Fin.natAdd n q)
      simpa only [Fin.append_right] using hid d
  change Fin.append (powerOperation w a) (fun _ : Fin m => d) ∈ R
  exact heq ▸ hmem

theorem exists_stronglyRich_ternary_slice [Nonempty D]
    {R : Set (Fin n → D)} (hn : 3 ≤ n) (hrich : StronglyRich R)
    {w : (Fin k → D) → D} (hR : IsSubuniverse (powerOperation w) R)
    (hid : IsIdempotent w) :
    ∃ T : Set (Fin 3 → D), StronglyRich T ∧ IsSubuniverse (powerOperation w) T := by
  obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le hn
  subst n
  let d : D := Classical.arbitrary D
  exact ⟨prefixSlice R (fun _ : Fin m => d), hrich.prefixSlice _, prefixSlice_closed hR hid d⟩

end ImpDichotomy.Algebra.OperationClone
