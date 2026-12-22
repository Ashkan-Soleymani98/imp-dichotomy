import ImpDichotomy.Reduction.Homogeneous.RationalBinarySyntax

/-! # Exact rational semantics of finite numbered constraint arrays

Natural-number valuations are merely a convenient presentation of finitely
many used positions. For a checked finite input their satisfiability is
proved equivalent to the literal finite rational instance.
-/

namespace ImpDichotomy.Reduction.Homogeneous.NumberedRational

open Complexity
noncomputable section

def erase {Λ : RationalLanguage} (c : RationalConstraint Λ ℕ) : BinaryInput.Unbounded.ConstraintData :=
  (c.symbol.val,List.ofFn c.scope)

theorem erase_injective (Λ : RationalLanguage) : Function.Injective (erase (Λ := Λ)) := by
  intro c e h
  cases c with
  | mk r scope =>
    cases e with
    | mk r' scope' =>
      have hr : r=r':=Fin.ext (congrArg Prod.fst h)
      subst r'
      have hs : scope=scope':=List.ofFn_inj.mp (congrArg Prod.snd h)
      subst scope'
      rfl

def Holds (Λ : RationalLanguage) (φ : ℕ → ℚ) (c : BinaryInput.Unbounded.ConstraintData) : Prop :=
  ∃ r : RationalConstraint Λ ℕ,erase r=c ∧ (φ ∘ r.scope)∈Λ.table r.symbol

theorem holds_erase {Λ : RationalLanguage} (φ : ℕ → ℚ) (c : RationalConstraint Λ ℕ) :
    Holds Λ φ (erase c) ↔ (φ ∘ c.scope)∈Λ.table c.symbol := by
  constructor
  · rintro ⟨r,hr,hh⟩
    have he:=erase_injective Λ hr
    subst r
    exact hh
  · exact fun h => ⟨c,rfl,h⟩

private theorem cast_scope_word {D : Type} {Γ : ImpDichotomy.Language D} {d : ℕ}
    (s t : TableSymbol Γ d) (h : t=s) (scope : Fin s.arity → ℕ) :
    List.ofFn (cast (congrArg (fun t : TableSymbol Γ d => Fin t.arity → ℕ) h.symm) scope)=List.ofFn scope := by
  cases h
  rfl

theorem erase_tableConstraint {D : Type} [Fintype D] (Γ : ImpDichotomy.Language D) (d : ℕ) (label : D → ℚ)
    (s : TableSymbol Γ d) (scope : Fin s.arity → ℕ) :
    erase (tableConstraint Γ d label s scope)=((Fintype.equivFin (TableSymbol Γ d) s).val,List.ofFn scope) := by
  apply Prod.ext
  · rfl
  · exact cast_scope_word s _ ((Fintype.equivFin (TableSymbol Γ d)).symm_apply_apply s) scope

theorem holds_tagged {D : Type} [Fintype D] (Γ : ImpDichotomy.Language D) (d : ℕ) (label : D → ℚ)
    (s : TableSymbol Γ d) (scope : Fin s.arity → ℕ) (φ : ℕ → ℚ) :
    Holds (fixedLanguage Γ d label) φ ((Fintype.equivFin (TableSymbol Γ d) s).val,List.ofFn scope) ↔
      (φ ∘ scope)∈s.table label := by
  rw [←erase_tableConstraint Γ d label s scope,holds_erase,tableConstraint_holds]

def Solutions (Λ : RationalLanguage) (raw : BinaryInput.Unbounded.InputData) : Set (ℕ → ℚ) :=
  {φ | ∀ c∈raw.2.1,Holds Λ φ c}

def numberConstraint {Λ : RationalLanguage} {n : ℕ} (c : Constraint (RationalBinary.metadataLanguage Λ) (Fin n)) :
    RationalConstraint Λ ℕ := ⟨c.symbol,fun i => (c.scope i).val⟩

theorem input_solutions_iff {Λ : RationalLanguage} (q : Input (RationalBinary.metadataLanguage Λ) 0) (φ : ℕ → ℚ) :
    φ∈Solutions Λ (BinaryInput.Unbounded.eraseInput q) ↔
      (fun x : Fin q.declarations.length => φ x.val)∈(RationalBinary.finiteInstance q).Solutions := by
  change (∀ c∈q.constraints.map BinaryInput.Unbounded.eraseConstraint,Holds Λ φ c) ↔
    ∀ c∈q.constraints.map RationalBinary.constraint,((fun x : Fin q.declarations.length => φ x.val) ∘ c.scope)∈Λ.table c.symbol
  simp only [List.forall_mem_map]
  apply forall_congr'
  intro c
  apply imp_congr_right
  intro hc
  exact holds_erase φ (numberConstraint c)

theorem input_satisfiable_iff {Λ : RationalLanguage} (q : Input (RationalBinary.metadataLanguage Λ) 0) :
    (Solutions Λ (BinaryInput.Unbounded.eraseInput q)).Nonempty ↔ (RationalBinary.finiteInstance q).Solutions.Nonempty := by
  constructor
  · rintro ⟨φ,hφ⟩
    exact ⟨fun x => φ x.val,(input_solutions_iff q φ).mp hφ⟩
  · rintro ⟨ψ,hψ⟩
    let φ : ℕ → ℚ:=fun x => if hx : x<q.declarations.length then ψ ⟨x,hx⟩ else 0
    refine ⟨φ,(input_solutions_iff q φ).mpr ?_⟩
    have he : (fun x : Fin q.declarations.length => φ x.val)=ψ := by
      funext x
      simp only [φ,dif_pos x.isLt]
    rw [he]
    exact hψ

end
end ImpDichotomy.Reduction.Homogeneous.NumberedRational
