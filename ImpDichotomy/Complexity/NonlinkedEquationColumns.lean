import ImpDichotomy.Complexity.NonlinkedPrimeRowCorrectness
import ImpDichotomy.Complexity.MachineNonlinkedImageEquations

/-! # Every actual learned sparse term uses an actual column of its own prime -/

namespace ImpDichotomy.Complexity.IndependentCoordinateMachine

variable {K F C : Type} [Field F] [Fintype F] [DecidableEq F]

def NamesIn (allowed : Set K) (state : State (K := K) (F := F) (C := C)) : Prop :=
  (∀ name ∈ state.1,name ∈ allowed) ∧ ∀ row ∈ state.2.1,∀ name ∈ row.1,name ∈ allowed

omit [Fintype F] in
theorem advance_namesIn (alphabet : List F)
    (solve : IndependentProjectionLearningMachine.Solve (K := K) (F := F) (C := C))
    (allowed : Set K) (k : K) (state : State (K := K) (F := F) (C := C))
    (hk : k ∈ allowed) (hstate : NamesIn allowed state) : NamesIn allowed (advance alphabet solve (k,state)) := by
  unfold advance
  split
  · refine ⟨?_,hstate.2⟩
    intro name hname
    rcases List.mem_append.mp hname with hname | hname
    · exact hstate.1 name hname
    · exact List.mem_singleton.mp hname ▸ hk
  · refine ⟨hstate.1,?_⟩
    intro rw hrw name hname
    rcases List.mem_cons.mp hrw with rfl | hrw
    · change name ∈ k :: state.1 at hname
      rcases List.mem_cons.mp hname with rfl | hname
      · exact hk
      · exact hstate.1 name hname
    · exact hstate.2 rw hrw name hname

omit [Fintype F] in
theorem fold_namesIn (alphabet : List F)
    (solve : IndependentProjectionLearningMachine.Solve (K := K) (F := F) (C := C))
    (allowed : Set K) (xs : List K) (state : State (K := K) (F := F) (C := C))
    (hxs : ∀ name ∈ xs,name ∈ allowed) (hstate : NamesIn allowed state) :
    NamesIn allowed (FoldMachine.fold (advance alphabet solve) xs state) := by
  induction xs generalizing state with
  | nil => exact hstate
  | cons k xs ih =>
    rw [FoldMachine.fold_cons]
    exact ih _ (fun name hname => hxs name (List.mem_cons_of_mem _ hname))
      (advance_namesIn alphabet solve allowed k state (hxs k List.mem_cons_self) hstate)

omit [Fintype F] in
theorem checkedRun_row_names_subset (alphabet : List F)
    (solve : IndependentProjectionLearningMachine.Solve (K := K) (F := F) (C := C)) (data : List K × C) :
    ∀ row ∈ (checkedRun alphabet solve data).2.2.1,row.1 ⊆ data.1 := by
  unfold checkedRun
  split
  · exact (fold_namesIn alphabet solve {name | name ∈ data.1} data.1 ([],([],data.2))
      (fun _ h => h) ⟨by simp,by simp⟩).2
  · intro row hrow
    cases hrow

end ImpDichotomy.Complexity.IndependentCoordinateMachine

namespace ImpDichotomy.Complexity.AffineSparseEquationMachine

variable (p : ℕ) [Fact p.Prime]

omit [Fact p.Prime] in
theorem term_column_mem (columns : List ℕ) (coefficients : List (ZMod p))
    (term : IndexedPrimeEquationMachine.SparseTerm) (hterm : term ∈ terms p (columns,coefficients)) :
    term.1 ∈ columns := by
  have he := RationalRowMachine.mapFrom_ofFn (termEntry p) coefficients 0 columns.length columns.get
  rw [List.ofFn_get] at he
  rw [terms,he] at hterm
  obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hterm
  exact List.get_mem columns i

end ImpDichotomy.Complexity.AffineSparseEquationMachine

namespace ImpDichotomy.Complexity.NonlinkedPrimeEquationMachine

open Algebra LinearKernelWitnessCatalogue LinearEquationDictionary ActiveLinearCoordinateMachine ActiveLinearCoordinateNameMachine

variable (p : ℕ) [Fact p.Prime]
variable {D : Type} [Fintype D] [DecidableEq D] {m : ℕ}

theorem run_own_prime_terms (w : (Fin m → D) → D) (hm : 2 ≤ m) (alphabet : List (ZMod p))
    (solve : ScopedInstanceMachine.Data (D := D) → Bool) (raw : ScopedInstanceMachine.Data (D := D))
    (e : IndexedPrimeEquationMachine.Equation) (he : e ∈ (run p w hm alphabet solve raw).2) :
    e.1 = p ∧ ∀ term ∈ e.2.2,term.1 ∈ columns w hm p raw := by
  obtain ⟨row,hrow,rfl⟩ := List.mem_map.mp he
  refine ⟨rfl,?_⟩
  intro term hterm
  have hcol : term.1 ∈ row.1.map (number (blockWidth w hm)) :=
    AffineSparseEquationMachine.term_column_mem p _ _ term hterm
  obtain ⟨name,hname,heq⟩ := List.mem_map.mp hcol
  have hnames : name ∈ names w hm p raw :=
    IndependentCoordinateMachine.checkedRun_row_names_subset alphabet
      (NonlinkedPartialCoordinateMachine.primeQuery p w hm solve) (names w hm p raw,raw) row hrow hname
  rw [←map_number w hm p raw]
  exact List.mem_map.mpr ⟨name,hnames,heq⟩

end ImpDichotomy.Complexity.NonlinkedPrimeEquationMachine

namespace ImpDichotomy.Complexity.NonlinkedImageEquationMachine

open Algebra LinearKernelWitnessCatalogue LinearEquationDictionary ActiveLinearCoordinateMachine

variable {D : Type} [Fintype D] [DecidableEq D] {m : ℕ}

theorem rows_own_prime_terms (w : (Fin m → D) → D) (hm : 2 ≤ m)
    (solve : ScopedInstanceMachine.Data (D := D) → Bool) (raw : ScopedInstanceMachine.Data (D := D))
    (e : IndexedPrimeEquationMachine.Equation) (he : e ∈ rows w hm solve raw) :
    ∃ q : primePalette w hm,e.1 = q.val ∧ ∀ term ∈ e.2.2,term.1 ∈ columns w hm q.val raw := by
  obtain ⟨q,hq⟩ := (mem_rows_iff w hm solve raw e).mp he
  letI : Fact q.val.Prime := ⟨primePalette_primes w hm q.property⟩
  exact ⟨q,NonlinkedPrimeEquationMachine.run_own_prime_terms q.val w hm
    (FiniteFieldPinMachine.alphabet (F := ZMod q.val)) solve raw e hq⟩

theorem own_prime_terms (w : (Fin m → D) → D) (hm : 2 ≤ m)
    (solve : ScopedInstanceMachine.Data (D := D) → Bool) (raw : ScopedInstanceMachine.Data (D := D))
    (q : primePalette w hm) (e : IndexedPrimeEquationMachine.Equation)
    (he : e ∈ rows w hm solve raw) (hprime : e.1 = q.val) :
    ∀ term ∈ e.2.2,term.1 ∈ columns w hm q.val raw := by
  obtain ⟨r,hr,hterms⟩ := rows_own_prime_terms w hm solve raw e he
  have heq : r = q := Subtype.ext (hr.symm.trans hprime)
  subst r
  exact hterms

end ImpDichotomy.Complexity.NonlinkedImageEquationMachine
