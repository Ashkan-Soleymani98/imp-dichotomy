import ImpDichotomy.Reduction.Homogeneous.SemilinearSyntax

/-! # The finite unions of rational lines used by the homogeneous encoding -/

namespace ImpDichotomy.Reduction.Homogeneous

open scoped Classical BigOperators

variable {r : ℕ}

def pointOnLine (w : ℚ) (a : Fin r → ℚ) : Fin (r+1) → ℚ :=
  Fin.cons w (fun i => w*a i)

def rationalLine (a : Fin r → ℚ) : Set (Fin (r+1) → ℚ) :=
  {v | ∀ i : Fin r,v i.succ=v 0*a i}

def lineFormula (a : Fin r → ℚ) : Formula (r+1) :=
  Formula.all (List.ofFn (fun i : Fin r =>
    Formula.equal (.var i.succ) (.scale (a i) (.var 0))))

@[simp] theorem holds_lineFormula (a : Fin r → ℚ) (v : Fin (r+1) → ℚ) :
    (lineFormula a).Holds v ↔ v∈rationalLine a := by
  simp [lineFormula,Formula.holds_all,Formula.Holds,AffineExpr.eval,rationalLine,mul_comm]

theorem mem_rationalLine_iff (a : Fin r → ℚ) (v : Fin (r+1) → ℚ) :
    v∈rationalLine a ↔ ∃ w : ℚ,v=pointOnLine w a := by
  constructor
  · intro hv
    refine ⟨v 0,?_⟩
    funext i
    cases i using Fin.cases with
    | zero => rfl
    | succ i => exact hv i
  · rintro ⟨w,rfl⟩
    intro i
    simp [pointOnLine]

def unionLines (patterns : Finset (Fin r → ℚ)) : Set (Fin (r+1) → ℚ) :=
  {v | ∃ a∈patterns,v∈rationalLine a}

theorem unionLines_semilinear (patterns : Finset (Fin r → ℚ)) : IsSemilinear (unionLines patterns) := by
  refine ⟨Formula.any (patterns.toList.map lineFormula),?_⟩
  intro v
  simp [unionLines,Formula.holds_any]

noncomputable def indexedLines {I : Type} [Fintype I] (patterns : I → Fin r → ℚ) :
    Set (Fin (r+1) → ℚ) := unionLines (Finset.univ.image patterns)

theorem mem_indexedLines {I : Type} [Fintype I] (patterns : I → Fin r → ℚ) (v : Fin (r+1) → ℚ) :
    v∈indexedLines patterns ↔ ∃ i : I,v∈rationalLine (patterns i) := by
  simp [indexedLines,unionLines]

theorem indexedLines_semilinear {I : Type} [Fintype I] (patterns : I → Fin r → ℚ) :
    IsSemilinear (indexedLines patterns) := unionLines_semilinear _

noncomputable def scaledTable {D : Type} (label : D → ℚ) (table : Finset (Fin r → D)) :
    Set (Fin (r+1) → ℚ) := unionLines (table.image (fun a => label ∘ a))

theorem mem_scaledTable {D : Type} (label : D → ℚ) (table : Finset (Fin r → D))
    (v : Fin (r+1) → ℚ) :
    v∈scaledTable label table ↔ ∃ a∈table,∀ i : Fin r,v i.succ=v 0*label (a i) := by
  simp [scaledTable,unionLines,rationalLine,Function.comp_def]

theorem scaledTable_semilinear {D : Type} (label : D → ℚ) (table : Finset (Fin r → D)) :
    IsSemilinear (scaledTable label table) := unionLines_semilinear _

theorem scaledTable_nonzero_cons_iff {D : Type} (label : D → ℚ) (hinj : Function.Injective label)
    (table : Finset (Fin r → D)) (w : ℚ) (hw : w≠0) (a : Fin r → D) :
    pointOnLine w (label ∘ a)∈scaledTable label table ↔ a∈table := by
  rw [mem_scaledTable]
  constructor
  · rintro ⟨b,hb,heq⟩
    have hab : a=b := by
      funext i
      apply hinj
      have h : w*label (a i)=w*label (b i) := by simpa [pointOnLine] using heq i
      exact mul_left_cancel₀ hw h
    exact hab ▸ hb
  · intro ha
    exact ⟨a,ha,by intro i; simp [pointOnLine]⟩

theorem scaledTable_zero_scale {D : Type} (label : D → ℚ) (table : Finset (Fin r → D))
    (v : Fin (r+1) → ℚ) (hv : v∈scaledTable label table) (hw : v 0=0) : v=0 := by
  obtain ⟨a,_,ha⟩ := (mem_scaledTable label table v).mp hv
  funext i
  cases i using Fin.cases with
  | zero => exact hw
  | succ i => simpa only [hw,zero_mul] using ha i

theorem zero_mem_scaledTable_iff {D : Type} (label : D → ℚ) (table : Finset (Fin r → D)) :
    (0 : Fin (r+1) → ℚ)∈scaledTable label table ↔ table.Nonempty := by
  simp [mem_scaledTable, Finset.Nonempty]

def additionTable : Set (Fin 3 → ℚ) := {v | v 0+v 1=v 2}
def nonzeroTable : Set (Fin 1 → ℚ) := {v | v 0≠0}

theorem additionTable_semilinear : IsSemilinear additionTable := by
  exact ⟨.equal (.add (.var 0) (.var 1)) (.var 2),fun _ => Iff.rfl⟩

theorem nonzeroTable_semilinear : IsSemilinear nonzeroTable := by
  exact ⟨.neg (.equal (.var 0) (.constant 0)),fun _ => Iff.rfl⟩

theorem zero_gate (z : ℚ) : z+z=z ↔ z=0 := by constructor <;> intro h <;> linarith

theorem negative_gate (z u v : ℚ) (hz : z=0) : u+v=z ↔ v= -u := by rw [hz]; constructor <;> intro h <;> linarith

theorem equality_gate (z u s : ℚ) (hz : z=0) : u+z=s ↔ s=u := by rw [hz,add_zero,eq_comm]

end ImpDichotomy.Reduction.Homogeneous
