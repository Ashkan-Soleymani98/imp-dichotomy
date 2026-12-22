import ImpDichotomy.Complexity.MachineWeakerCoordinateSupport
import ImpDichotomy.Complexity.StrictWeakeningGuards
import ImpDichotomy.Complexity.ScopedSolverRecursionMeasure

/-! # Unary support calls are genuine strictly earlier compatible instances -/

namespace ImpDichotomy.Complexity.WeakerCoordinateSupportMachine

open Algorithm Algebra ScopedDomainUpdateMachine ScopedSolverRecursion LocalWeakeningMachine

variable {D : Type} [Fintype D] [DecidableEq D] {n R r : ℕ} {w : (Fin r→D)→D}

def pinValues (Q : CSP.ScopedInstance (Fin n) D) (x : Fin n) (v : D) : Finset D :=
  (Q.domains x).filter (fun a => a=v)

def pinned (Q : CSP.ScopedInstance (Fin n) D) (x : Fin n) (v : D) :
    CSP.ScopedInstance (Fin n) D := Q.withDomains (updatedDomains Q x (pinValues Q x v))

theorem pinValues_subset (Q : CSP.ScopedInstance (Fin n) D) (x : Fin n) (v : D) :
    pinValues Q x v⊆Q.domains x := Finset.filter_subset _ _

theorem pin_represents (Q : CSP.ScopedInstance (Fin n) D)
    (raw : ScopedInstanceMachine.Data (D := D)) (hraw : ScopedInstanceMachine.Represents Q raw)
    (x : Fin n) (v : D) :
    ScopedInstanceMachine.Represents (pinned Q x v) (pin (v,(x.val,raw))) := by
  have heq : pin (v,(x.val,raw))=update (raw,(x.val,pinValues Q x v)) := by
    simp only [pin,hraw.2.1,DomainTableMachine.lookup_ofFn,pinValues]
  rw [heq]
  exact update_represents Q raw hraw x (pinValues Q x v)

theorem pinned_good (hw : IsIdempotent w) (Q : CSP.ScopedInstance (Fin n) D)
    (hQ : Good w R Q) (x : Fin n) (v : D) : Good w R (pinned Q x v) := by
  refine ⟨hQ.1.withDomains _,?_,hQ.2.2⟩
  apply updatedDomains_isSubuniverse Q x _ w hQ.2.1
  intro rows hrows
  refine Finset.mem_filter.mpr ⟨hQ.2.1 x rows (fun i => (Finset.mem_filter.mp (hrows i)).1),?_⟩
  have heq : rows=(fun _ => v) := funext (fun i => (Finset.mem_filter.mp (hrows i)).2)
  exact (congrArg w heq).trans (hw v)

theorem pinned_maxDomainSize_le (Q : CSP.ScopedInstance (Fin n) D) (x : Fin n) (v : D) :
    (pinned Q x v).maxDomainSize≤Q.maxDomainSize := by
  apply Finset.sup_le
  intro y hy
  exact (Finset.card_le_card (updatedDomains_subset Q x _ (pinValues_subset Q x v) y)).trans
    (Finset.le_sup (f := fun y => (Q.domains y).card) hy)

theorem pinned_satisfiable_iff (Q : CSP.ScopedInstance (Fin n) D) (x : Q.vars) (v : D) :
    (∃φ,φ∈(pinned Q x.val v).Solutions) ↔ ∃φ,φ∈Q.Solutions ∧ φ x=v := by
  constructor
  · rintro ⟨φ,hφ⟩
    have hx : φ x∈pinValues Q x.val v := by
      simpa only [pinned,CSP.ScopedInstance.withDomains,updatedDomains,if_pos rfl] using hφ.1 x
    exact ⟨φ,⟨fun y => updatedDomains_subset Q x.val _ (pinValues_subset Q x.val v) y.val (hφ.1 y),
      hφ.2⟩,(Finset.mem_filter.mp hx).2⟩
  · rintro ⟨φ,hφ,hx⟩
    refine ⟨φ,?_,hφ.2⟩
    intro y
    change φ y∈updatedDomains Q x.val (pinValues Q x.val v) y.val
    by_cases hy : y.val=x.val
    · have hyx : y=x := Subtype.ext hy
      subst y
      simp only [updatedDomains,if_true,pinValues,Finset.mem_filter]
      exact ⟨hφ.1 x,hx⟩
    · simpa only [updatedDomains,hy,if_false] using hφ.1 y

theorem pinned_strictInstance_earlier (P : CSP.ScopedInstance (Fin n) D)
    (hP : P.IsOneConsistent) (hne : P.constraints≠[]) (hcard : P.BoundedArity R)
    (x : Fin n) (v : D) :
    Earlier R P (pinned (strictInstance w P hcard P.domains) x v) := by
  refine Or.inr ⟨pinned_maxDomainSize_le _ x v,?_⟩
  exact strictInstance_languageRank_lt P hP hne hcard _
    (updatedDomains_subset _ x _ (pinValues_subset _ x v))

theorem weaker_values_correct (hw : IsIdempotent w)
    (P : CSP.ScopedInstance (Fin n) D) (hP : P.IsOneConsistent) (hne : P.constraints≠[])
    (hcard : P.BoundedArity R) (hclosed : ∀x,IsSubuniverse w (P.domains x : Set D))
    (raw : ScopedInstanceMachine.Data (D := D)) (hraw : ScopedInstanceMachine.Represents P raw)
    (solve : ScopedInstanceMachine.Data (D := D)→Bool)
    (hIH : ∀Q : CSP.ScopedInstance (Fin n) D,∀rawQ,
      Earlier R P Q → Good w R Q → ScopedInstanceMachine.Represents Q rawQ →
        (solve rawQ=true ↔ ∃φ,φ∈Q.Solutions))
    (x : P.vars) (v : D) :
    v∈values solve (x.val.val,simultaneousStrict (R := R) w raw) ↔
      ∃φ,φ∈(strictInstance w P hcard P.domains).Solutions ∧ φ x=v := by
  rw [mem_values]
  let Q := strictInstance w P hcard P.domains
  have hQ : Good w R Q :=
    ⟨strictInstance_boundedArity P hcard P.domains,hclosed,strictInstance_tables_closed P hcard P.domains⟩
  rw [hIH (pinned Q x.val v) _ (pinned_strictInstance_earlier P hP hne hcard x.val v)
    (pinned_good hw Q hQ x.val v)
    (pin_represents Q _ (simultaneousStrict_represents P hcard raw hraw) x.val v)]
  exact pinned_satisfiable_iff Q x v

end ImpDichotomy.Complexity.WeakerCoordinateSupportMachine
