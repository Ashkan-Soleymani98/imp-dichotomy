import ImpDichotomy.Complexity.MachineAllStrictWeakenings
import ImpDichotomy.Complexity.ScopedStrictWeakeningInstance

/-! # Exact correctness of the simultaneous strict-weakening TM2 writer -/

namespace ImpDichotomy.Complexity.LocalWeakeningMachine

open Algorithm LocalWeakeningCatalogue

variable {D : Type} [Fintype D] [DecidableEq D] {n R r : ℕ} {w : (Fin r→D)→D}

theorem write_represents (c : CSP.ScopedConstraint (Fin n) D)
    (hc : c.scope.card≤R) (domains : CSP.Domains (Fin n) D)
    (raw : ScopedTableMachine.ConstraintData (D := D))
    (hraw : ScopedTableMachine.Represents c raw) :
    List.Forall₂ ScopedTableMachine.Represents
      ((strict w (template c hc domains)).map (scopedRecipe c hc domains))
      (write (R := R) w (raw,List.ofFn domains)) := by
  rw [write,classify_represents c hc domains raw hraw]
  simp only [LocalWeakeningCatalogue.writeStrict,List.map_map]
  have hlist (recipes : List (Recipe D c.scope.card)) :
      List.Forall₂ ScopedTableMachine.Represents
        (recipes.map (scopedRecipe c hc domains))
        (recipes.map (fun recipe => instantiate (erase recipe,raw.1))) := by
    induction recipes with
    | nil => exact .nil
    | cons recipe recipes ih =>
      exact .cons (instantiated_recipe_represents c hc domains recipe raw hraw) ih
  exact hlist _

theorem strictAvailable_represents (P : CSP.ScopedInstance (Fin n) D)
    (hcard : ∀c∈P.constraints,c.scope.card≤R)
    (domains : CSP.Domains (Fin n) D)
    (raws : List (ScopedTableMachine.ConstraintData (D := D)))
    (hraws : List.Forall₂ ScopedTableMachine.Represents P.constraints raws) :
    List.Forall₂ ScopedTableMachine.Represents (strictConstraints w P hcard domains)
      (raws.flatMap (fun raw => write (R := R) w (raw,List.ofFn domains))) := by
  apply List.rel_flatten
  apply List.forall₂_of_length_eq_of_get
  · simpa only [List.length_ofFn,List.length_map] using hraws.length_eq
  · intro i hi hj
    have hiP : i<P.constraints.length := by simpa only [List.length_ofFn] using hi
    have hiRaw : i<raws.length := by simpa only [List.length_map] using hj
    have hrep := write_represents (w := w) (P.constraints.get ⟨i,hiP⟩)
      (hcard _ (List.get_mem _ _)) domains (raws.get ⟨i,hiRaw⟩) (hraws.get hiP hiRaw)
    simpa only [List.get_eq_getElem,List.getElem_ofFn,List.getElem_map] using hrep

theorem simultaneousStrict_represents (P : CSP.ScopedInstance (Fin n) D)
    (hcard : ∀c∈P.constraints,c.scope.card≤R)
    (raw : ScopedInstanceMachine.Data (D := D)) (hraw : ScopedInstanceMachine.Represents P raw) :
    ScopedInstanceMachine.Represents (strictInstance w P hcard P.domains)
      (simultaneousStrict (R := R) w raw) := by
  refine ⟨hraw.1,hraw.2.1,?_⟩
  change List.Forall₂ ScopedTableMachine.Represents (strictConstraints w P hcard P.domains)
    (raw.2.2.flatMap (fun c => write (R := R) w (c,raw.2.1)))
  rw [hraw.2.1]
  exact strictAvailable_represents P hcard P.domains raw.2.2 hraw.2.2

end ImpDichotomy.Complexity.LocalWeakeningMachine
