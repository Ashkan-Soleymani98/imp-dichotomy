import ImpDichotomy.Complexity.MachineHomogeneousTables
import ImpDichotomy.Reduction.Homogeneous.NumberedRationalSemantics

/-! # Exact rational semantics of the actual numbered table primitives -/

namespace ImpDichotomy.Complexity.HomogeneousTableMachine

open Reduction.Homogeneous

variable {D : Type} [Fintype D]

theorem holds_addition (Γ : Language D) (d : ℕ) (label : D → ℚ) (φ : ℕ → ℚ) (r : ℕ × ℕ × ℕ) :
    NumberedRational.Holds (fixedLanguage Γ d label) φ (addition Γ d r) ↔ AdditionChains.Row.Holds φ r := by
  have hw : List.ofFn (AdditionChains.Row.scope r)=rowScope r := by cases r with | mk a bc => cases bc; rfl
  have h:=NumberedRational.holds_tagged Γ d label (.inr (.inr false)) (AdditionChains.Row.scope r) φ
  rw [hw] at h
  exact h.trans (AdditionChains.Row.holds_iff_additionTable φ r).symm

theorem holds_additions (Γ : Language D) (d : ℕ) (label : D → ℚ) (φ : ℕ → ℚ) (rs : List (ℕ × ℕ × ℕ)) :
    (∀ c∈additions Γ d rs,NumberedRational.Holds (fixedLanguage Γ d label) φ c) ↔ AdditionChains.Holds φ rs := by
  simp only [additions,List.forall_mem_map,holds_addition,AdditionChains.Holds]

theorem holds_nonzero (Γ : Language D) (d : ℕ) (label : D → ℚ) (φ : ℕ → ℚ) (out : ℕ) :
    NumberedRational.Holds (fixedLanguage Γ d label) φ (nonzero Γ d out) ↔ φ out≠0 := by
  have h:=NumberedRational.holds_tagged Γ d label (.inr (.inr true)) (fun _ : Fin 1 => out) φ
  exact h

theorem scaledScope_ofFn {r : ℕ} (scope : Fin r → ℕ) :
    scaledScope (List.ofFn scope)=List.ofFn (Fin.cons 1 (fun i => 2+scope i)) := by
  simp only [scaledScope,IndexShiftMachine.indices,List.map_ofFn,List.ofFn_cons,Function.comp_def]

theorem holds_domain (Γ : Language D) (d : ℕ) (label : D → ℚ) (φ : ℕ → ℚ) (x : ℕ) :
    NumberedRational.Holds (fixedLanguage Γ d label) φ (tag Γ d (.inl (.inl ())),[1,2+x]) ↔
      Fin.cons (φ 1) (fun _ : Fin 1 => φ (2+x))∈scaledTable label (Finset.univ : Finset (Fin 1 → D)) := by
  have hw : List.ofFn (Fin.cons 1 (fun _ : Fin 1 => 2+x))=[1,2+x]:=rfl
  rw [←hw]
  have h:=NumberedRational.holds_tagged Γ d label (.inl (.inl ())) (Fin.cons 1 (fun _ : Fin 1 => 2+x)) φ
  rw [Fin.comp_cons] at h
  exact h

theorem holds_original (Γ : Language D) (d : ℕ) (label : D → ℚ) {n : ℕ}
    (φ : ℕ → ℚ) (c : Constraint Γ (Fin n)) :
    NumberedRational.Holds (fixedLanguage Γ d label) φ (original Γ d (BinaryInput.Unbounded.eraseConstraint c)) ↔
      Fin.cons (φ 1) (fun i => φ (2+(c.scope i).val))∈scaledTable label (Γ.table c.symbol) := by
  change NumberedRational.Holds _ φ (originalName Γ d c.symbol.val,scaledScope (List.ofFn (fun i => (c.scope i).val))) ↔ _
  rw [originalName_symbol,scaledScope_ofFn]
  have h:=NumberedRational.holds_tagged Γ d label (.inl (.inr c.symbol)) (Fin.cons 1 (fun i => 2+(c.scope i).val)) φ
  rw [Fin.comp_cons] at h
  exact h

theorem ofFn_snoc {A : Type} {r : ℕ} (f : Fin r → A) (last : A) :
    List.ofFn (Fin.snoc f last)=List.ofFn f++[last] := by
  rw [List.ofFn_succ']
  simp only [Fin.snoc_castSucc,Fin.snoc_last,List.concat_eq_append]

theorem holds_monomial (Γ : Language D) (d : ℕ) (label : D → ℚ) (φ : ℕ → ℚ)
    (s : MonomialShape d) (scope : Fin s.arity → ℕ) (out : ℕ) :
    (∀ c∈monomial Γ d ((some s,List.ofFn scope),out),NumberedRational.Holds (fixedLanguage Γ d label) φ c) ↔
      Fin.cons (φ 1) (Fin.snoc (fun j => φ (2+scope j)) (φ out))∈s.table label := by
  rw [monomial_some]
  simp only [List.forall_mem_singleton]
  have hw : 1::(IndexShiftMachine.indices (List.ofFn scope,2)++[out])=
      List.ofFn (Fin.cons 1 (Fin.snoc (fun j => 2+scope j) out)) := by
    simp only [List.ofFn_cons,ofFn_snoc,IndexShiftMachine.indices,List.map_ofFn,Function.comp_def]
  rw [hw]
  have h:=NumberedRational.holds_tagged Γ d label (.inr (.inl s)) (Fin.cons 1 (Fin.snoc (fun j => 2+scope j) out)) φ
  rw [Fin.comp_cons,Fin.comp_snoc] at h
  exact h

end ImpDichotomy.Complexity.HomogeneousTableMachine
