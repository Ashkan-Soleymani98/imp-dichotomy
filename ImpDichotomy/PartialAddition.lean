import ImpDichotomy.Algebra.TaylorCyclic
import Mathlib.GroupTheory.OrderOfElement

/-!
# Partial addition on finite subsets of an abelian group

This develops Appendix C.1 using the paper's literal ternary relation,
with its original finite-domain Taylor definition. A cyclic operation
decomposes along disjoint coordinate spikes; no additivity or subgroup
closure is assumed in that decomposition.
-/

namespace ImpDichotomy.PartialAddition

open Algebra Reconstruction
open scoped Classical BigOperators

variable {H : Type} [AddCommGroup H] [Fintype H]

noncomputable def language (A : Finset H) : Language A :=
  ⟨1,fun _ => 3,fun _ => Finset.univ.filter (fun a : Fin 3 → A => (a 0).val+(a 1).val=(a 2).val)⟩

@[simp] theorem mem_table (A : Finset H) (a : Fin 3 → A) :
    a∈(language A).table (0 : Fin 1) ↔ (a 0).val+(a 1).val=(a 2).val := by simp [language]

theorem preserves_addition {A : Finset H} {r : ℕ} (t : (Fin r → A) → A)
    (ht : Preserves (language A) t) (a b c : Fin r → A)
    (h : ∀ i,(a i).val+(b i).val=(c i).val) :
    (t a).val+(t b).val=(t c).val := by
  have hrows (i : Fin r) : (![a i,b i,c i] : Fin 3 → A)∈(language A).table (0 : Fin 1) :=
    (mem_table A _).mpr (h i)
  have hout := (mem_table A _).mp (ht (0 : Fin 1) (fun i => ![a i,b i,c i]) hrows)
  simpa only [Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two] using hout

def spike (A : Finset H) (h0 : (0 : H)∈A) {r : ℕ} (j : Fin r) (a : A) : Fin r → A :=
  fun i => if i=j then a else ⟨0,h0⟩

def masked (A : Finset H) (h0 : (0 : H)∈A) {r : ℕ} (S : Finset (Fin r)) (a : Fin r → A) : Fin r → A :=
  fun i => if i∈S then a i else ⟨0,h0⟩

theorem masked_add_spike (A : Finset H) (h0 : (0 : H)∈A) {r : ℕ}
    (S : Finset (Fin r)) (j : Fin r) (hj : j∉S) (a : Fin r → A) (i : Fin r) :
    (masked A h0 S a i).val+(spike A h0 j (a j) i).val=
      (masked A h0 (insert j S) a i).val := by
  by_cases hij : i=j
  · subst i
    simp [masked,spike,hj]
  · by_cases hi : i∈S <;> simp [masked,spike,hij,hi]

theorem masked_decomposition (A : Finset H) (h0 : (0 : H)∈A) {r : ℕ}
    (t : (Fin r → A) → A) (ht : Preserves (language A) t) (hid : IsIdempotent t)
    (a : Fin r → A) (S : Finset (Fin r)) :
    (t (masked A h0 S a)).val=∑ j∈S,(t (spike A h0 j (a j))).val := by
  induction S using Finset.induction_on with
  | empty =>
    have hz : masked A h0 ∅ a=(fun _ => ⟨0,h0⟩) := by funext i; simp [masked]
    rw [hz,hid]
    simp
  | @insert j S hj ih =>
    have hadd := preserves_addition t ht (masked A h0 S a) (spike A h0 j (a j))
      (masked A h0 (insert j S) a) (masked_add_spike A h0 S j hj a)
    rw [← hadd,ih,Finset.sum_insert hj]
    exact add_comm _ _

theorem spike_decomposition (A : Finset H) (h0 : (0 : H)∈A) {r : ℕ}
    (t : (Fin r → A) → A) (ht : Preserves (language A) t) (hid : IsIdempotent t)
    (a : Fin r → A) : (t a).val=∑ j : Fin r,(t (spike A h0 j (a j))).val := by
  have hm : masked A h0 Finset.univ a=a := by funext i; simp [masked]
  simpa only [hm] using masked_decomposition A h0 t ht hid a Finset.univ

theorem spike_rotate {A : Finset H} (h0 : (0 : H)∈A) {n : ℕ} (j : Fin n) (a : A) :
    (fun i => spike A h0 j.succ a (finRotate (n+1) i))=spike A h0 j.castSucc a := by
  have hrotate : finRotate (n+1) j.castSucc=j.succ := finRotate_of_lt j.isLt
  funext i
  have heq : finRotate (n+1) i=j.succ ↔ i=j.castSucc := by
    rw [← hrotate]
    exact (finRotate (n+1)).injective.eq_iff
  simp only [spike,heq]

theorem cyclic_spike_constant (A : Finset H) (h0 : (0 : H)∈A) {n : ℕ}
    (t : (Fin (n+1) → A) → A) (hc : IsFinCyclic t) (a : A) (j : Fin (n+1)) :
    t (spike A h0 j a)=t (spike A h0 0 a) := by
  induction j using Fin.induction with
  | zero => rfl
  | succ j ih =>
    have h := hc (spike A h0 j.succ a)
    rw [spike_rotate h0 j a] at h
    exact h.symm.trans ih

theorem cyclic_sum_decomposition (A : Finset H) (h0 : (0 : H)∈A) {n : ℕ}
    (t : (Fin (n+1) → A) → A) (ht : Preserves (language A) t) (hid : IsIdempotent t)
    (hc : IsFinCyclic t) (a : Fin (n+1) → A) :
    (t a).val=∑ j : Fin (n+1),(t (spike A h0 0 (a j))).val := by
  rw [spike_decomposition A h0 t ht hid]
  apply Finset.sum_congr rfl
  intro j _
  exact congrArg Subtype.val (cyclic_spike_constant A h0 t hc (a j) j)

end ImpDichotomy.PartialAddition
