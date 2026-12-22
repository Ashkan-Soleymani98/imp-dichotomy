import ImpDichotomy.Complexity.MachineHomogeneousTables
import ImpDichotomy.Reduction.Homogeneous.RationalBinarySyntax

/-! # Fixed-symbol arities and exact scope validation of emitted table rows -/

namespace ImpDichotomy.Complexity.HomogeneousTableMachine

open Reduction.Homogeneous BinaryInput.Unbounded

variable {D : Type} [Fintype D]

noncomputable def metadataLanguage (Γ : Language D) (d : ℕ) (label : D → ℚ) := RationalBinary.metadataLanguage (fixedLanguage Γ d label)

theorem tag_lt (Γ : Language D) (d : ℕ) (label : D → ℚ) (s : TableSymbol Γ d) :
    tag Γ d s<(metadataLanguage Γ d label).relationCount := (Fintype.equivFin (TableSymbol Γ d) s).isLt

theorem tag_arity (Γ : Language D) (d : ℕ) (label : D → ℚ) (s : TableSymbol Γ d) :
    (metadataLanguage Γ d label).arity ⟨tag Γ d s,tag_lt Γ d label s⟩=s.arity := by
  change TableSymbol.arity ((Fintype.equivFin (TableSymbol Γ d)).symm
    (⟨tag Γ d s,tag_lt Γ d label s⟩ : Fin (Fintype.card (TableSymbol Γ d))))=s.arity
  have hi : (⟨tag Γ d s,tag_lt Γ d label s⟩ : Fin (Fintype.card (TableSymbol Γ d)))=
      Fintype.equivFin (TableSymbol Γ d) s := Fin.ext rfl
  rw [hi,Equiv.symm_apply_apply]

theorem tagged_valid_iff (Γ : Language D) (d : ℕ) (label : D → ℚ) (n : ℕ)
    (s : TableSymbol Γ d) (scope : List ℕ) :
    ConstraintValid (metadataLanguage Γ d label) n (tag Γ d s,scope) ↔
      scope.length=s.arity ∧ ∀ x∈scope,x<n := by
  rw [ConstraintValid,dif_pos (tag_lt Γ d label s),tag_arity]

theorem addition_valid (Γ : Language D) (d : ℕ) (label : D → ℚ) (n : ℕ) (r : ℕ × ℕ × ℕ)
    (h : ∀ x∈rowScope r,x<n) : ConstraintValid (metadataLanguage Γ d label) n (addition Γ d r) := by
  rw [addition,tagged_valid_iff]
  exact ⟨rfl,h⟩

theorem nonzero_valid (Γ : Language D) (d : ℕ) (label : D → ℚ) (n out : ℕ) (h : out<n) :
    ConstraintValid (metadataLanguage Γ d label) n (nonzero Γ d out) := by
  rw [nonzero,tagged_valid_iff]
  exact ⟨rfl,by simpa only [List.mem_singleton,forall_eq] using h⟩

theorem original_valid (Γ : Language D) (d : ℕ) (label : D → ℚ) (oldN newN : ℕ)
    (c : ConstraintData) (hc : ConstraintValid Γ oldN c) (hw : 1<newN)
    (hb : ∀ x,x<oldN → 2+x<newN) :
    ConstraintValid (metadataLanguage Γ d label) newN (original Γ d c) := by
  let i : Fin Γ.relationCount:=⟨c.1,hc.name_lt⟩
  have hname : originalName Γ d c.1=tag Γ d (.inl (.inr i)):=originalName_symbol Γ d i
  rw [original,hname,tagged_valid_iff]
  constructor
  · simp only [scaledScope,IndexShiftMachine.indices,List.length_cons,List.length_map,TableSymbol.arity]
    rw [hc.arity]
  · intro x hx
    simp only [scaledScope,IndexShiftMachine.indices,List.mem_cons,List.mem_map] at hx
    rcases hx with rfl|⟨a,ha,rfl⟩
    · exact hw
    · exact hb a (hc.indices a ha)

theorem monomial_valid (Γ : Language D) (d : ℕ) (label : D → ℚ) (n : ℕ) (s : MonomialShape d)
    (scope : List ℕ) (out : ℕ) (hlen : scope.length=s.arity) (hw : 1<n)
    (hs : ∀ x∈scope,2+x<n) (ho : out<n) :
    ∀ c∈monomial Γ d ((some s,scope),out),ConstraintValid (metadataLanguage Γ d label) n c := by
  intro c hc
  rw [monomial_some] at hc
  have he : c=(tag Γ d (.inr (.inl s)),1::(IndexShiftMachine.indices (scope,2)++[out])):=List.mem_singleton.mp hc
  subst c
  rw [tagged_valid_iff]
  constructor
  · simp only [List.length_cons,List.length_append,IndexShiftMachine.indices,List.length_map,List.length_nil,TableSymbol.arity,hlen]
  · intro x hx
    simp only [List.mem_cons,List.mem_append,IndexShiftMachine.indices,List.mem_map,List.not_mem_nil,or_false] at hx
    rcases hx with rfl|⟨a,ha,rfl⟩|rfl
    · exact hw
    · exact hs a ha
    · exact ho

end ImpDichotomy.Complexity.HomogeneousTableMachine
