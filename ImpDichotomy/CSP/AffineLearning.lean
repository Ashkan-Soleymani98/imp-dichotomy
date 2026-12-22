import Mathlib

/-!
# Learning an affine equation from membership queries

This is the coordinate-perturbation step in Zhuk's linear case. Once an
outside point is known, querying one coordinate at a time recovers the
normalized equation, including the empty-hyperplane case. The alphabet is
an explicit complete finite list; no finite-choice enumeration is computed.
-/

namespace ImpDichotomy.CSP.AffineLearning

open scoped BigOperators

variable {K : Type} [Field K] [DecidableEq K] {n : ℕ}

def linearValue (c v : Fin n → K) : K := ∑ i, c i * v i

omit [DecidableEq K] in
theorem linearValue_update (c t : Fin n → K) (i : Fin n) (a : K) :
    linearValue c (Function.update t i a) = linearValue c t + c i * (a - t i) := by
  have hinput : Function.update t i a = t + Pi.single i (a - t i) := by
    funext j
    by_cases hji : j = i
    · subst j; simp
    · simp [Function.update_of_ne hji, Pi.single_eq_of_ne hji]
  rw [hinput]
  simp only [linearValue, Pi.add_apply, mul_add, Finset.sum_add_distrib]
  congr 1
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hji
    simp [Pi.single_eq_of_ne hji]
  · simp

def correction (alphabet : List K) (oracle : (Fin n → K) → Bool)
    (t : Fin n → K) (i : Fin n) : Option K :=
  (alphabet.filter (fun a => a ≠ t i)).find? (fun a => oracle (Function.update t i a))

def learnedCoefficient (alphabet : List K) (oracle : (Fin n → K) → Bool)
    (t : Fin n → K) (i : Fin n) : K :=
  match correction alphabet oracle t i with
  | none => 0
  | some a => (a - t i)⁻¹

theorem oracle_update_iff (oracle : (Fin n → K) → Bool)
    (c : Fin n → K) (b : K) (horacle : ∀ v, oracle v = true ↔ linearValue c v = b)
    (t : Fin n → K) (i : Fin n) (a : K) :
    oracle (Function.update t i a) = true ↔ c i * (a - t i) = b - linearValue c t := by
  rw [horacle, linearValue_update]
  constructor <;> intro h <;> linear_combination h

theorem learnedCoefficient_eq (alphabet : List K) (complete : ∀ a, a ∈ alphabet)
    (oracle : (Fin n → K) → Bool) (c : Fin n → K) (b : K)
    (horacle : ∀ v, oracle v = true ↔ linearValue c v = b)
    (t : Fin n → K) (houtside : linearValue c t ≠ b) (i : Fin n) :
    learnedCoefficient alphabet oracle t i = c i / (b - linearValue c t) := by
  have hδ : b - linearValue c t ≠ 0 := sub_ne_zero.mpr (Ne.symm houtside)
  unfold learnedCoefficient
  cases hfind : correction alphabet oracle t i with
  | none =>
    have hci : c i = 0 := by
      by_contra hci
      let a := t i + (b - linearValue c t) / c i
      have hdiff : a - t i = (b - linearValue c t) / c i := by dsimp [a]; ring
      have hne : a ≠ t i := by
        apply sub_ne_zero.mp
        rw [hdiff]
        exact div_ne_zero hδ hci
      have hmem : a ∈ alphabet.filter (fun a => a ≠ t i) :=
        List.mem_filter.mpr ⟨complete a, by simpa only [decide_eq_true_eq] using hne⟩
      have hfalse := List.find?_eq_none.mp hfind a hmem
      have htrue : oracle (Function.update t i a) = true := by
        apply (oracle_update_iff oracle c b horacle t i a).mpr
        rw [hdiff]
        field_simp
      exact hfalse htrue
    simp [hci]
  | some a =>
    have htrue := List.find?_some hfind
    have hmem := List.mem_of_find?_eq_some hfind
    have hne : a ≠ t i := by
      simpa only [List.mem_filter, decide_eq_true_eq] using
        (List.mem_filter.mp hmem).2
    have hdiff : a - t i ≠ 0 := sub_ne_zero.mpr hne
    have heq := (oracle_update_iff oracle c b horacle t i a).mp htrue
    apply (eq_div_iff hδ).mpr
    rw [← heq]
    field_simp

structure AnchoredEquation (K : Type) (n : ℕ) where
  anchor : Fin n → K
  coefficients : Fin n → K
  target : K

def AnchoredEquation.Holds (e : AnchoredEquation K n) (v : Fin n → K) : Prop :=
  (∑ i, e.coefficients i * (v i - e.anchor i)) = e.target

instance anchoredEquationHoldsDecidable (e : AnchoredEquation K n) (v : Fin n → K) :
    Decidable (e.Holds v) := by
  unfold AnchoredEquation.Holds
  infer_instance

def equationFromOutside (alphabet : List K) (oracle : (Fin n → K) → Bool)
    (t : Fin n → K) : AnchoredEquation K n :=
  ⟨t, learnedCoefficient alphabet oracle t, 1⟩

theorem equationFromOutside_correct (alphabet : List K) (complete : ∀ a, a ∈ alphabet)
    (oracle : (Fin n → K) → Bool) (c : Fin n → K) (b : K)
    (horacle : ∀ v, oracle v = true ↔ linearValue c v = b)
    (t : Fin n → K) (houtside : linearValue c t ≠ b) (v : Fin n → K) :
    (equationFromOutside alphabet oracle t).Holds v ↔ linearValue c v = b := by
  have hδ : b - linearValue c t ≠ 0 := sub_ne_zero.mpr (Ne.symm houtside)
  change (∑ i, learnedCoefficient alphabet oracle t i * (v i - t i)) = 1 ↔ _
  simp only [learnedCoefficient_eq alphabet complete oracle c b horacle t houtside]
  have hsum : (∑ i, c i / (b - linearValue c t) * (v i - t i)) =
      (linearValue c v - linearValue c t) / (b - linearValue c t) := by
    simp only [div_mul_eq_mul_div, ← Finset.sum_div, mul_sub, Finset.sum_sub_distrib, linearValue]
    ring
  rw [hsum, div_eq_iff hδ, one_mul]
  constructor <;> intro h <;> linear_combination h

/-- Search with an explicit number of calls to the Boolean predicate. -/
def countedFind {A : Type} (predicate : A → Bool) : List A → Option A × ℕ
  | [] => (none, 0)
  | a :: rest => if predicate a then (some a, 1) else
      let r := countedFind predicate rest
      (r.1, r.2 + 1)

theorem countedFind_result {A : Type} (predicate : A → Bool) (xs : List A) :
    (countedFind predicate xs).1 = xs.find? predicate := by
  induction xs with
  | nil => rfl
  | cons a rest ih =>
    simp only [countedFind]
    split_ifs with h
    · simp [h]
    · simp [h, ih]

theorem countedFind_calls_le {A : Type} (predicate : A → Bool) (xs : List A) :
    (countedFind predicate xs).2 ≤ xs.length := by
  induction xs with
  | nil => exact Nat.zero_le _
  | cons a rest ih =>
    simp only [countedFind]
    split_ifs
    · exact Nat.succ_le_succ (Nat.zero_le _)
    · exact Nat.succ_le_succ ih

/-- The finite vector stores each coordinate search result once. -/
def equationFromOutsideResult (alphabet : List K) (oracle : (Fin n → K) → Bool)
    (t : Fin n → K) : AnchoredEquation K n × ℕ :=
  let results := Vector.ofFn (fun i : Fin n => countedFind
    (fun a => oracle (Function.update t i a)) (alphabet.filter (fun a => a ≠ t i)))
  (⟨t, (fun i => match (results[i.val]).1 with | none => 0 | some a => (a - t i)⁻¹), 1⟩,
    ∑ i : Fin n, (results[i.val]).2)

theorem equationFromOutsideResult_equation (alphabet : List K)
    (oracle : (Fin n → K) → Bool) (t : Fin n → K) :
    (equationFromOutsideResult alphabet oracle t).1 = equationFromOutside alphabet oracle t := by
  simp only [equationFromOutsideResult, Vector.getElem_ofFn, Fin.eta, countedFind_result]
  rfl

theorem equationFromOutsideResult_calls_le (alphabet : List K)
    (oracle : (Fin n → K) → Bool) (t : Fin n → K) :
    (equationFromOutsideResult alphabet oracle t).2 ≤ n * alphabet.length := by
  simp only [equationFromOutsideResult, Vector.getElem_ofFn, Fin.eta]
  calc
    _ ≤ ∑ _i : Fin n, alphabet.length := Finset.sum_le_sum (fun i _ =>
      (countedFind_calls_le _ _).trans (List.length_filter_le _ _))
    _ = _ := by simp

def outsideProbes (K : Type) [Zero K] [One K] (n : ℕ) : List (Fin n → K) :=
  0 :: List.ofFn (fun i : Fin n => Pi.single i 1)

omit [DecidableEq K] in
theorem outsideProbes_length : (outsideProbes K n).length = n + 1 := by
  simp [outsideProbes]

omit [DecidableEq K] in
theorem no_outside_probe_full (oracle : (Fin n → K) → Bool)
    (c : Fin n → K) (b : K) (horacle : ∀ v, oracle v = true ↔ linearValue c v = b)
    (hnone : (outsideProbes K n).find? (fun v => !(oracle v)) = none) :
    ∀ v, linearValue c v = b := by
  have htrue (v : Fin n → K) (hv : v ∈ outsideProbes K n) : oracle v = true := by
    have h := List.find?_eq_none.mp hnone v hv
    cases heq : oracle v with
    | false => simp only [heq, Bool.not_false, not_true_eq_false] at h
    | true => rfl
  have hb : b = 0 := by
    have h := (horacle 0).mp (htrue 0 (by simp [outsideProbes]))
    simpa [linearValue] using h.symm
  have hc (i : Fin n) : c i = 0 := by
    have h := (horacle (Pi.single i 1)).mp
      (htrue _ (List.mem_cons_of_mem 0 (List.mem_ofFn.mpr ⟨i, rfl⟩)))
    simpa [linearValue, hb, Pi.single_apply] using h
  intro v
  simp [linearValue, hc, hb]

def learnEquation (alphabet : List K) (oracle : (Fin n → K) → Bool) : AnchoredEquation K n × ℕ :=
  let probe := countedFind (fun v => !(oracle v)) (outsideProbes K n)
  match probe.1 with
  | none => (⟨0, 0, 0⟩, probe.2)
  | some t =>
    let result := equationFromOutsideResult alphabet oracle t
    (result.1, probe.2 + result.2)

/-- The full procedure also recognizes the full and empty solution sets. -/
theorem learnEquation_correct (alphabet : List K) (complete : ∀ a, a ∈ alphabet)
    (oracle : (Fin n → K) → Bool) (c : Fin n → K) (b : K)
    (horacle : ∀ v, oracle v = true ↔ linearValue c v = b) (v : Fin n → K) :
    (learnEquation alphabet oracle).1.Holds v ↔ linearValue c v = b := by
  unfold learnEquation
  dsimp only
  split
  · rename_i hnone
    have hfind := (countedFind_result (fun v => !(oracle v)) (outsideProbes K n)).symm.trans hnone
    have hfull := no_outside_probe_full oracle c b horacle hfind v
    simp only [AnchoredEquation.Holds, Pi.zero_apply, zero_mul, Finset.sum_const_zero, hfull]
  · rename_i t hsome
    have hfind := (countedFind_result (fun v => !(oracle v)) (outsideProbes K n)).symm.trans hsome
    have hout : linearValue c t ≠ b := by
      intro h
      have hor : oracle t = true := (horacle t).mpr h
      have hnot := List.find?_some hfind
      simp only [hor, Bool.not_true, Bool.false_eq_true] at hnot
    change (equationFromOutsideResult alphabet oracle t).1.Holds v ↔ _
    rw [equationFromOutsideResult_equation]
    exact equationFromOutside_correct alphabet complete oracle c b horacle t hout v

/-- A count for the stated membership-query program, not a TM runtime bound. -/
theorem learnEquation_calls_le (alphabet : List K) (oracle : (Fin n → K) → Bool) :
    (learnEquation alphabet oracle).2 ≤ n + 1 + n * alphabet.length := by
  have hprobe := countedFind_calls_le (fun v => !(oracle v)) (outsideProbes K n)
  rw [outsideProbes_length] at hprobe
  unfold learnEquation
  dsimp only
  split
  · exact hprobe.trans (Nat.le_add_right _ _)
  · rename_i t _
    exact Nat.add_le_add hprobe (equationFromOutsideResult_calls_le alphabet oracle t)

omit [Field K] in
theorem correction_candidates_length_add_one_le (alphabet : List K)
    (complete : ∀ a, a ∈ alphabet) (a : K) :
    (alphabet.filter (fun b => b ≠ a)).length + 1 ≤ alphabet.length := by
  have hle := List.length_filter_le (fun b => decide (b ≠ a)) alphabet
  have hne : (alphabet.filter (fun b => b ≠ a)).length ≠ alphabet.length := by
    intro heq
    have h := List.length_filter_eq_length_iff.mp heq a (complete a)
    simp only [ne_eq, not_true_eq_false, decide_false, Bool.false_eq_true] at h
  omega

theorem equationFromOutsideResult_calls_le_sharp (alphabet : List K)
    (complete : ∀ a, a ∈ alphabet) (oracle : (Fin n → K) → Bool) (t : Fin n → K) :
    (equationFromOutsideResult alphabet oracle t).2 ≤ n * (alphabet.length - 1) := by
  simp only [equationFromOutsideResult, Vector.getElem_ofFn, Fin.eta]
  calc
    _ ≤ ∑ _i : Fin n, (alphabet.length - 1) := Finset.sum_le_sum (fun i _ => by
      have hc := countedFind_calls_le (fun a => oracle (Function.update t i a))
        (alphabet.filter (fun a => a ≠ t i))
      have hl := correction_candidates_length_add_one_le alphabet complete (t i)
      omega)
    _ = _ := by simp

/-- The paper's `|K|*n+1` bound when the complete alphabet lists each value
once. More generally the actual list length gives this same bound. -/
theorem learnEquation_calls_le_sharp (alphabet : List K) (complete : ∀ a, a ∈ alphabet)
    (oracle : (Fin n → K) → Bool) :
    (learnEquation alphabet oracle).2 ≤ alphabet.length * n + 1 := by
  have hprobe := countedFind_calls_le (fun v => !(oracle v)) (outsideProbes K n)
  rw [outsideProbes_length] at hprobe
  have hlen : alphabet.length - 1 + 1 = alphabet.length := by
    have hpos : 0 < alphabet.length := List.length_pos_iff.mpr (by
      intro hempty
      have hm := complete 0
      simp only [hempty, List.not_mem_nil] at hm)
    omega
  have hbound : n + 1 + n * (alphabet.length - 1) = alphabet.length * n + 1 := by
    calc
      _ = n * (alphabet.length - 1 + 1) + 1 := by ring
      _ = _ := by rw [hlen]; ring
  unfold learnEquation
  dsimp only
  split
  · calc
      _ ≤ n + 1 := hprobe
      _ ≤ n + 1 + n * (alphabet.length - 1) := Nat.le_add_right _ _
      _ = _ := hbound
  · rename_i t _
    exact (Nat.add_le_add hprobe
      (equationFromOutsideResult_calls_le_sharp alphabet complete oracle t)).trans_eq hbound

end ImpDichotomy.CSP.AffineLearning
