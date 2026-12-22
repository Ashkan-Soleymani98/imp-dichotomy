import ImpDichotomy.Reduction.Homogeneous.ScaledTables

/-!
# The fixed finite monomial-table palette of Supplement E

A table records one common scale, positive powers of its distinct input
positions, and an output containing exactly one scale factor.  The finite
palette depends only on the domain, language and degree bound.  Input
variable names and rational circuit coefficients do not enlarge it.
-/

namespace ImpDichotomy.Reduction.Homogeneous

open scoped BigOperators Classical

/-- Positive, nonconstant exponent patterns of total degree at most `d`. -/
def MonomialShape (d : ℕ) :=
  {s : (k : Fin (d+1)) × (Fin k.val → Fin (d+1)) //
    0<s.1.val ∧ (∀ i,0<(s.2 i).val) ∧ ∑ i,(s.2 i).val≤d}

noncomputable instance (d : ℕ) : Fintype (MonomialShape d) := by
  classical
  unfold MonomialShape
  infer_instance

namespace MonomialShape

def arity {d : ℕ} (s : MonomialShape d) : ℕ := s.val.1.val
def exponent {d : ℕ} (s : MonomialShape d) (i : Fin s.arity) : ℕ := (s.val.2 i).val

theorem arity_pos {d : ℕ} (s : MonomialShape d) : 0<s.arity := s.property.1
theorem exponent_pos {d : ℕ} (s : MonomialShape d) (i : Fin s.arity) :
    0<s.exponent i := s.property.2.1 i
theorem total_le {d : ℕ} (s : MonomialShape d) : ∑ i,s.exponent i≤d :=
  s.property.2.2

def value {d : ℕ} (s : MonomialShape d) (a : Fin s.arity → ℚ) : ℚ :=
  ∏ i,a i^s.exponent i

def pattern {D : Type} {d : ℕ} (s : MonomialShape d) (label : D → ℚ)
    (a : Fin s.arity → D) : Fin (s.arity+1) → ℚ :=
  Fin.snoc (label ∘ a) (s.value (label ∘ a))

noncomputable def table {D : Type} [Fintype D] {d : ℕ}
    (s : MonomialShape d) (label : D → ℚ) : Set (Fin (s.arity+2) → ℚ) :=
  indexedLines (s.pattern label)

theorem table_semilinear {D : Type} [Fintype D] {d : ℕ}
    (s : MonomialShape d) (label : D → ℚ) : IsSemilinear (s.table label) :=
  indexedLines_semilinear _

theorem mem_table_iff {D : Type} [Fintype D] {d : ℕ}
    (s : MonomialShape d) (label : D → ℚ) (v : Fin (s.arity+2) → ℚ) :
    v∈s.table label ↔ ∃ a : Fin s.arity → D,
      (∀ i,v i.castSucc.succ=v 0*label (a i)) ∧
      v (Fin.last (s.arity+1))=v 0*s.value (label ∘ a) := by
  rw [table,mem_indexedLines]
  constructor
  · rintro ⟨a,ha⟩
    refine ⟨a,?_,?_⟩
    · intro i
      simpa [rationalLine,pattern] using ha i.castSucc
    · simpa [rationalLine,pattern] using ha (Fin.last s.arity)
  · rintro ⟨a,ha,hlast⟩
    refine ⟨a,?_⟩
    intro i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simpa [pattern] using hlast
    · simpa [pattern] using ha j

theorem table_nonzero_iff {D : Type} [Fintype D] {d : ℕ}
    (s : MonomialShape d) (label : D → ℚ) (hinj : Function.Injective label)
    (w y : ℚ) (hw : w≠0) (a : Fin s.arity → D) :
    Fin.cons w (Fin.snoc (fun i => w*label (a i)) y)∈s.table label ↔
      y=w*s.value (label ∘ a) := by
  rw [mem_table_iff]
  constructor
  · rintro ⟨b,hb,hlast⟩
    have hab : a=b := by
      funext i
      apply hinj
      exact mul_left_cancel₀ hw (by simpa using hb i)
    simpa [hab] using hlast
  · intro hy
    exact ⟨a,by intro i; simp,by simpa using hy⟩

theorem table_zero_scale {D : Type} [Fintype D] {d : ℕ}
    (s : MonomialShape d) (label : D → ℚ) {v : Fin (s.arity+2) → ℚ}
    (hv : v∈s.table label) (hw : v 0=0) : v=0 := by
  obtain ⟨a,ha⟩ := (mem_indexedLines (s.pattern label) v).mp hv
  funext i
  cases i using Fin.cases with
  | zero => exact hw
  | succ i => simpa only [hw,zero_mul] using ha i

theorem degree_zero_empty : IsEmpty (MonomialShape 0) := by
  refine ⟨fun s => ?_⟩
  have hpos := s.arity_pos
  have hlt := s.val.1.isLt
  change s.arity<1 at hlt
  omega

end MonomialShape

/-- Relation names before the once-for-all finite numbering. -/
def TableSymbol {D : Type} (Γ : Language D) (d : ℕ) :=
  (Unit ⊕ Fin Γ.relationCount) ⊕ (MonomialShape d ⊕ Bool)

noncomputable instance {D : Type} (Γ : Language D) (d : ℕ) :
    Fintype (TableSymbol Γ d) := by
  unfold TableSymbol
  infer_instance

def TableSymbol.arity {D : Type} {Γ : Language D} {d : ℕ} : TableSymbol Γ d → ℕ
  | .inl (.inl _) => 2
  | .inl (.inr r) => Γ.arity r+1
  | .inr (.inl s) => s.arity+2
  | .inr (.inr false) => 3
  | .inr (.inr true) => 1

noncomputable def TableSymbol.table {D : Type} [Fintype D] {Γ : Language D} {d : ℕ}
    (label : D → ℚ) : (s : TableSymbol Γ d) → Set (Fin s.arity → ℚ)
  | .inl (.inl _) => scaledTable label (Finset.univ : Finset (Fin 1 → D))
  | .inl (.inr r) => scaledTable label (Γ.table r)
  | .inr (.inl s) => s.table label
  | .inr (.inr false) => additionTable
  | .inr (.inr true) => nonzeroTable

theorem TableSymbol.semilinear {D : Type} [Fintype D] {Γ : Language D} {d : ℕ}
    (label : D → ℚ) (s : TableSymbol Γ d) : IsSemilinear (s.table label) := by
  rcases s with (u|r)|(s|b)
  · exact scaledTable_semilinear _ _
  · exact scaledTable_semilinear _ _
  · exact s.table_semilinear _
  · cases b
    · exact additionTable_semilinear
    · exact nonzeroTable_semilinear

/-- One fixed finite rational semilinear language for fixed `D`, `Γ` and `d`. -/
noncomputable def fixedLanguage {D : Type} [Fintype D] (Γ : Language D) (d : ℕ)
    (label : D → ℚ) : RationalLanguage where
  relationCount := Fintype.card (TableSymbol Γ d)
  arity r := TableSymbol.arity ((Fintype.equivFin (TableSymbol Γ d)).symm r)
  table r := TableSymbol.table label ((Fintype.equivFin (TableSymbol Γ d)).symm r)
  semilinear r := TableSymbol.semilinear label _

end ImpDichotomy.Reduction.Homogeneous
