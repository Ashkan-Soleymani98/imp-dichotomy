import Mathlib

/-!
# Uniform idempotent iterates on a finite carrier

There is a positive exponent which makes every self-map of a fixed finite
set idempotent. Transient bounds and periods are obtained from the finite
orbits, and one common multiple handles all self-map/point pairs. This is
the finite ingredient used to normalize weak near-unanimity operations.
-/

namespace ImpDichotomy.Algebra

variable {D : Type}

theorem iterate_add_period_of_eq (f : D → D) (x : D) {m p : ℕ}
    (h : f^[m + p] x = f^[m] x) (r : ℕ) (hr : m ≤ r) :
    f^[r + p] x = f^[r] x := by
  calc
    f^[r + p] x = f^[r - m] (f^[m + p] x) := by
      rw [← Function.iterate_add_apply]
      congr 1
      omega
    _ = f^[r - m] (f^[m] x) := congrArg (f^[r - m]) h
    _ = f^[r] x := by rw [← Function.iterate_add_apply, Nat.sub_add_cancel hr]

theorem iterate_add_mul_period_of_eq (f : D → D) (x : D) {m p : ℕ}
    (h : f^[m + p] x = f^[m] x) (r : ℕ) (hr : m ≤ r) (q : ℕ) :
    f^[r + q * p] x = f^[r] x := by
  induction q with
  | zero => simp
  | succ q ih =>
    rw [Nat.succ_mul, ← Nat.add_assoc,
      iterate_add_period_of_eq f x h (r + q * p) (by omega), ih]

theorem exists_transient_period [Finite D] (f : D → D) (x : D) :
    ∃ m p : ℕ, 0 < p ∧ f^[m + p] x = f^[m] x := by
  obtain ⟨a, b, hne, heq⟩ := Finite.exists_ne_map_eq_of_infinite (fun n : ℕ => f^[n] x)
  rcases lt_or_gt_of_ne hne with hab | hba
  · exact ⟨a, b - a, by omega, by rw [Nat.add_sub_of_le hab.le]; exact heq.symm⟩
  · exact ⟨b, a - b, by omega, by rw [Nat.add_sub_of_le hba.le]; exact heq⟩

/-- The common exponent is independent of both the self-map and its argument.
The empty-carrier case is included. No algorithmic time bound is claimed. -/
theorem exists_uniform_idempotent_iterate [Fintype D] :
    ∃ N : ℕ, 0 < N ∧ ∀ (f : D → D) (x : D), f^[N] (f^[N] x) = f^[N] x := by
  classical
  let Index := (D → D) × D
  have hperiod (i : Index) : ∃ m p : ℕ, 0 < p ∧ i.1^[m + p] i.2 = i.1^[m] i.2 :=
    exists_transient_period i.1 i.2
  choose transient period hpositive hrepeats using hperiod
  let P : ℕ := ∏ i : Index, period i
  let M : ℕ := ∑ i : Index, transient i
  let N : ℕ := P * (M + 1)
  have hP : 0 < P := Finset.prod_pos (fun i _ => hpositive i)
  have hN : 0 < N := Nat.mul_pos hP (Nat.succ_pos _)
  refine ⟨N, hN, ?_⟩
  intro f x
  let i : Index := (f, x)
  have htransient : transient i ≤ N := by
    have hle : transient i ≤ M :=
      Finset.single_le_sum (fun j _ => Nat.zero_le (transient j)) (Finset.mem_univ i)
    have hlarge : M + 1 ≤ P * (M + 1) := by nlinarith
    exact hle.trans ((Nat.le_succ M).trans hlarge)
  have hdiv : period i ∣ N :=
    dvd_mul_of_dvd_left (Finset.dvd_prod_of_mem _ (Finset.mem_univ i)) (M + 1)
  obtain ⟨q, hq⟩ := hdiv
  have hmul : q * period i = N := (Nat.mul_comm q (period i)).trans hq.symm
  have h := iterate_add_mul_period_of_eq f x (hrepeats i) N htransient q
  rw [hmul] at h
  simpa only [Function.iterate_add_apply] using h

end ImpDichotomy.Algebra
