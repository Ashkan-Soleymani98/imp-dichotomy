import ImpDichotomy.Algebra.TaylorCyclic
import ImpDichotomy.Reduction.Core

/-!
# The actual Boolean not-all-equal template is a non-Taylor core

A cyclic ternary polymorphism would map the three basis tuples to a
constant tuple, which the relation excludes. The proved prime cyclic-term
theorem therefore rules out a Taylor polymorphism. This module asserts no
NP-hardness of the template.
-/

namespace ImpDichotomy.Reduction.BooleanNAE

open Algebra Reconstruction

def Predicate (a : Fin 3 → Fin 2) : Prop := ¬(a 0 = a 1 ∧ a 1 = a 2)

def language : Language (Fin 2) :=
  ⟨1,fun _ => 3,fun _ => Finset.univ.filter (fun a : Fin 3 → Fin 2 => ¬(a 0 = a 1 ∧ a 1 = a 2))⟩

theorem mem_table (a : Fin 3 → Fin 2) : a ∈ language.table (0 : Fin 1) ↔ Predicate a := by
  simp [language,Predicate]

theorem constant_not_mem (a : Fin 2) : (fun _ : Fin 3 => a) ∉ language.table (0 : Fin 1) := by
  simp [language,Predicate]

def basis0 : Fin 3 → Fin 2 := ![1,0,0]
def basis1 : Fin 3 → Fin 2 := ![0,1,0]
def basis2 : Fin 3 → Fin 2 := ![0,0,1]
def rows : Fin 3 → Fin 3 → Fin 2 := ![basis0,basis1,basis2]

theorem no_cyclic_ternary (t : (Fin 3 → Fin 2) → Fin 2)
    (ht : Preserves language t) (hc : IsFinCyclic t) : False := by
  have h20 : t basis2 = t basis0 := by
    have h := hc basis0
    have heq : (fun i => basis0 (finRotate 3 i)) = basis2 := by decide
    rw [heq] at h
    exact h
  have h01 : t basis0 = t basis1 := by
    have h := hc basis1
    have heq : (fun i => basis1 (finRotate 3 i)) = basis0 := by decide
    rw [heq] at h
    exact h
  have hrows (i : Fin 3) : rows i ∈ language.table (0 : Fin 1) := by
    fin_cases i <;> simp [rows,basis0,basis1,basis2,language,Predicate]
  have hout := ht (0 : Fin 1) rows hrows
  have hcolumn (j : Fin 3) : (fun i => rows i j) = rows j := by
    fin_cases j <;> funext i <;> fin_cases i <;> rfl
  have heq : (fun j => t (fun i => rows i j)) = fun _ => t basis0 := by
    funext j
    rw [hcolumn]
    fin_cases j
    · rfl
    · exact h01.symm
    · exact h20
  exact constant_not_mem (t basis0) (heq ▸ hout)

theorem not_hasTaylor : ¬HasTaylor language := by
  intro h
  obtain ⟨t,ht,_,hc⟩ := hasTaylor_exists_prime_cyclic_polymorphism language h
    (by decide : Nat.Prime 3) (by norm_num)
  exact no_cyclic_ternary t ht hc

theorem isCore : IsCore language := by
  intro h
  have hrow : (![0,0,1] : Fin 3 → Fin 2) ∈ language.table (0 : Fin 1) := by
    simp [language,Predicate]
  have hnot : h.val (0 : Fin 2) ≠ h.val (1 : Fin 2) := by
    intro heq
    have hout := h.property (0 : Fin 1) ![0,0,1] hrow
    rw [mem_table] at hout
    exact hout ⟨rfl,heq⟩
  intro x y hxy
  fin_cases x <;> fin_cases y
  · rfl
  · exact False.elim (hnot hxy)
  · exact False.elim (hnot hxy.symm)
  · rfl

end ImpDichotomy.Reduction.BooleanNAE
