import ImpDichotomy.CSP.EssentialRepairInterpolation

/-!
# Forward and reverse pointed values at actual coordinate repairs

Interpolation along the repair edge gives both the one-repair value
and the reversed pointed value. The latter uses the literal complement
of a singleton and the proved arity annihilator. These statements concern
the original operation followed by the coordinate map.
-/

namespace ImpDichotomy.CSP.Relations

open Algebra CoordinateBlocks
open scoped BigOperators

variable {I : Type} [Fintype I] [DecidableEq I]
variable {A B : I → Type} {G : Type} [AddCommGroup G] {m : ℕ}

theorem mapped_component_row_chart_zero
    {R : Set (∀ i,A i)} {S : Set (∀ i,B i)}
    (Ω : ∀ i,A i → B i) (hΩ : ∀ a ∈ R,mapCoordinates Ω a ∈ S)
    (seed : ∀ i,B i) (chart : ∀ i,FilledBlockCarrier S seed i → G)
    (hchart : ∀ row : ∀ i,FilledBlockCarrier S seed i,
      filledBlockEmbed row∈S → (∑ i,chart i (row i))=0)
    (a : ∀ i,A i) (ha : a∈R)
    (hpath : Reaches (deletionHull S) seed (mapCoordinates Ω a)) :
    (∑ i,filledCoordinateFunction S seed chart Ω i (a i))=0 := by
  let hx (i : I) : Ω i (a i)∈coordinateImage (deletionHull S) seed i :=
    ⟨mapCoordinates Ω a,hpath,rfl⟩
  let target : ∀ i,FilledBlockCarrier S seed i := fun i => ⟨Ω i (a i),hx i⟩
  calc
    (∑ i,filledCoordinateFunction S seed chart Ω i (a i)) = ∑ i,chart i (target i) := by
      apply Finset.sum_congr rfl
      intro i _
      exact filledCoordinateFunction_eq S seed chart Ω i (a i) (hx i)
    _ = 0 := hchart target (hΩ a ha)

noncomputable def hullRepairValues {R : Set (∀ i,A i)} (a : ∀ i,A i)
    (ha : a∈deletionHull R) : ∀ i,A i :=
  fun i => Classical.choose ((mem_deletionCylinder_iff a i).mp (Set.mem_iInter.mp ha i))

omit [Fintype I] in
theorem hullRepairValues_mem {R : Set (∀ i,A i)} (a : ∀ i,A i)
    (ha : a∈deletionHull R) (i : I) :
    Function.update a i (hullRepairValues a ha i)∈R :=
  Classical.choose_spec ((mem_deletionCylinder_iff a i).mp (Set.mem_iInter.mp ha i))

theorem essential_repair_pointed_forward
    (w : ∀ i,(Fin m → A i) → A i) {R : Set (∀ i,A i)} {S : Set (∀ i,B i)}
    (hR : IsSubuniverse (productOperation w) R) (hw : ∀ i,IsWeakNearUnanimity (w i))
    (Ω : ∀ i,A i → B i) (hΩ : ∀ a ∈ R,mapCoordinates Ω a ∈ S)
    (a b : ∀ i,A i) (ha : a∈deletionHull R)
    (hrepair : ∀ i,Function.update a i (b i)∈R)
    (seed : ∀ i,B i) (hpath : Reaches (deletionHull S) seed (mapCoordinates Ω a))
    (chart : ∀ i,FilledBlockCarrier S seed i → G)
    (hchart : ∀ row : ∀ i,FilledBlockCarrier S seed i,
      filledBlockEmbed row∈S → (∑ i,chart i (row i))=0)
    (horder : ∀ x : G,(m-1) • x=0)
    (i j l : I) (hij : i ≠ j) (hil : i ≠ l) (hjl : j ≠ l) (p : Fin m) :
    filledCoordinateFunction S seed chart Ω i (pointed (w i) p (a i) (b i))=
      filledCoordinateFunction S seed chart Ω i (b i) := by
  have h := essential_repair_interpolation w hR hw Ω hΩ a b ha hrepair
    seed hpath chart hchart horder i j l hij hil hjl p {p}
  simp only [Finset.mem_singleton,Finset.card_singleton,one_nsmul] at h
  change filledCoordinateFunction S seed chart Ω i (pointed (w i) p (a i) (b i))=_ at h
  exact h.trans (by abel)

theorem essential_repair_pointed_reverse
    (w : ∀ i,(Fin m → A i) → A i) {R : Set (∀ i,A i)} {S : Set (∀ i,B i)}
    (hR : IsSubuniverse (productOperation w) R) (hw : ∀ i,IsWeakNearUnanimity (w i))
    (Ω : ∀ i,A i → B i) (hΩ : ∀ a ∈ R,mapCoordinates Ω a ∈ S)
    (a b : ∀ i,A i) (ha : a∈deletionHull R)
    (hrepair : ∀ i,Function.update a i (b i)∈R)
    (seed : ∀ i,B i) (hpath : Reaches (deletionHull S) seed (mapCoordinates Ω a))
    (chart : ∀ i,FilledBlockCarrier S seed i → G)
    (hchart : ∀ row : ∀ i,FilledBlockCarrier S seed i,
      filledBlockEmbed row∈S → (∑ i,chart i (row i))=0)
    (horder : ∀ x : G,(m-1) • x=0)
    (i j l : I) (hij : i ≠ j) (hil : i ≠ l) (hjl : j ≠ l) (p : Fin m) :
    filledCoordinateFunction S seed chart Ω i (pointed (w i) p (b i) (a i))=
      filledCoordinateFunction S seed chart Ω i (a i) := by
  have h := essential_repair_interpolation w hR hw Ω hΩ a b ha hrepair
    seed hpath chart hchart horder i j l hij hil hjl p (Finset.univ.erase p)
  have hargs : (fun slot : Fin m => if slot∈Finset.univ.erase p then b i else a i)=
      oneException (b i) (a i) p := by
    funext slot
    by_cases hsp : slot=p <;> simp [oneException,hsp]
  rw [hargs,Finset.card_erase_of_mem (Finset.mem_univ p),Finset.card_univ,Fintype.card_fin,
    horder,add_zero] at h
  exact h

end ImpDichotomy.CSP.Relations
