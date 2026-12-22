import ImpDichotomy.Complexity.MachineFiniteTableau
import ImpDichotomy.Algorithm.NumberedSingletons

/-!
# The fixed finite language of local verifier tableau rules

Control/state and stack columns share a tagged finite carrier. There are
only fixed unary, binary, ternary and five-argument relations, independent of the
input length and the dimensions of the eventual tableau.
-/

namespace ImpDichotomy.Complexity.TableauCSP

open Turing TM2Micro Algorithm.NumberedSingletons

abbrev Value (tm : FinTM2) := PackedControl tm ⊕ PackedColumn tm

noncomputable instance valueFintype (tm : FinTM2) : Fintype (Value tm) := by
  unfold Value
  infer_instance

inductive Rule (A : Type)
  | control | column | stateStep | cellStep (first : Bool) | blank
  | unary (allowed : Finset A) | binary (allowed : Finset (Fin 2 → A))
  deriving DecidableEq, Fintype

def arity {A : Type} : Rule A → ℕ
  | .stateStep => 3
  | .binary _ => 2
  | .cellStep _ => 5
  | _ => 1

def Holds (tm : FinTM2) : (r : Rule (Value tm)) → (Fin (arity r) → Value tm) → Prop
  | .control, a => ∃ c : PackedControl tm, a (0 : Fin 1) = Sum.inl c
  | .column, a => ∃ c : PackedColumn tm, a (0 : Fin 1) = Sum.inr c
  | .stateStep, a =>
      match a (0 : Fin 3), a (1 : Fin 3), a (2 : Fin 3) with
      | .inl before, .inr head, .inl after =>
          unpackControl tm after = nextControlState tm.m (unpackControl tm before).1
            (unpackControl tm before).2 (unpackColumn tm head)
      | _,_,_ => False
  | .cellStep first, a =>
      match a (0 : Fin 5), a (1 : Fin 5), a (2 : Fin 5), a (3 : Fin 5), a (4 : Fin 5) with
      | .inl state, .inr left, .inr current, .inr right, .inr after =>
          unpackColumn tm after = nextCells (unpackControl tm state).1 (unpackControl tm state).2 first
            (unpackColumn tm left) (unpackColumn tm current) (unpackColumn tm right)
      | _,_,_,_,_ => False
  | .blank, a => ∃ c : PackedColumn tm, a (0 : Fin 1) = Sum.inr c ∧ unpackColumn tm c = fun _ => none
  | .unary R, a => a (0 : Fin 1) ∈ R
  | .binary R, a => a ∈ R

noncomputable def table (tm : FinTM2) (r : Rule (Value tm)) : Finset (Fin (arity r) → Value tm) := by
  classical
  exact Finset.univ.filter (Holds tm r)

noncomputable def language (tm : FinTM2) : ImpDichotomy.Language (Value tm) :=
  numberedLanguage (Fintype.equivFin (Rule (Value tm))) arity (table tm)

noncomputable def atom (tm : FinTM2) {X : Type} (r : Rule (Value tm)) (scope : Fin (arity r) → X) :
    Constraint (language tm) X :=
  numberedConstraint (Fintype.equivFin (Rule (Value tm))) arity (table tm) r scope

theorem atom_satisfied_iff (tm : FinTM2) {X : Type} (r : Rule (Value tm)) (scope : Fin (arity r) → X)
    (assignment : X → Value tm) :
    (atom tm r scope).Satisfied assignment ↔ Holds tm r (assignment ∘ scope) := by
  classical
  rw [atom, numberedConstraint_satisfied_iff]
  simp only [table, Finset.mem_filter, Finset.mem_univ, true_and]

theorem holds_control (tm : FinTM2) (c : PackedControl tm) : Holds tm .control ![Sum.inl c] :=
  ⟨c,rfl⟩

theorem holds_column (tm : FinTM2) (c : PackedColumn tm) : Holds tm .column ![Sum.inr c] :=
  ⟨c,rfl⟩

theorem holds_stateStep (tm : FinTM2) (before after : PackedControl tm) (head : PackedColumn tm) :
    Holds tm .stateStep ![Sum.inl before,Sum.inr head,Sum.inl after] ↔
      unpackControl tm after = nextControlState tm.m (unpackControl tm before).1
        (unpackControl tm before).2 (unpackColumn tm head) := Iff.rfl

theorem holds_cellStep (tm : FinTM2) (first : Bool) (state : PackedControl tm)
    (left current right after : PackedColumn tm) :
    Holds tm (.cellStep first) ![Sum.inl state,Sum.inr left,Sum.inr current,Sum.inr right,Sum.inr after] ↔
      unpackColumn tm after = nextCells (unpackControl tm state).1 (unpackControl tm state).2 first
        (unpackColumn tm left) (unpackColumn tm current) (unpackColumn tm right) := Iff.rfl

theorem holds_blank (tm : FinTM2) (c : PackedColumn tm) : Holds tm .blank ![Sum.inr c] ↔
    unpackColumn tm c = fun _ => none := by
  constructor
  · rintro ⟨d,heq,hblank⟩
    have hcd : c = d := Sum.inr.inj heq
    exact hcd.symm ▸ hblank
  · intro h
    exact ⟨c,rfl,h⟩

theorem holds_unary (tm : FinTM2) (R : Finset (Value tm)) (v : Value tm) :
    Holds tm (.unary R) ![v] ↔ v ∈ R := Iff.rfl

theorem holds_binary (tm : FinTM2) (R : Finset (Fin 2 → Value tm)) (a b : Value tm) :
    Holds tm (.binary R) ![a,b] ↔ ![a,b] ∈ R := Iff.rfl

def family {D X : Type} {Γ : ImpDichotomy.Language D} {n : ℕ} (cs : Fin n → Constraint Γ X) : Instance Γ X :=
  ⟨List.ofFn cs⟩

theorem family_solutions {D X : Type} {Γ : ImpDichotomy.Language D} {n : ℕ}
    (cs : Fin n → Constraint Γ X) (assignment : X → D) :
    assignment ∈ (family cs).Solutions ↔ ∀ i, (cs i).Satisfied assignment := by
  constructor
  · intro h i
    exact h _ (List.mem_ofFn.mpr ⟨i,rfl⟩)
  · intro h c hc
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hc
    exact h i

def grid {D X : Type} {Γ : ImpDichotomy.Language D} {n m : ℕ}
    (cs : Fin n → Fin m → Constraint Γ X) : Instance Γ X :=
  ⟨(List.finRange n).flatMap (fun i => List.ofFn (cs i))⟩

theorem grid_solutions {D X : Type} {Γ : ImpDichotomy.Language D} {n m : ℕ}
    (cs : Fin n → Fin m → Constraint Γ X) (assignment : X → D) :
    assignment ∈ (grid cs).Solutions ↔ ∀ i j, (cs i j).Satisfied assignment := by
  constructor
  · intro h i j
    exact h _ (List.mem_flatMap.mpr ⟨i,List.mem_finRange i,List.mem_ofFn.mpr ⟨j,rfl⟩⟩)
  · intro h c hc
    obtain ⟨i,_,hc⟩ := List.mem_flatMap.mp hc
    obtain ⟨j,rfl⟩ := List.mem_ofFn.mp hc
    exact h i j

end ImpDichotomy.Complexity.TableauCSP
