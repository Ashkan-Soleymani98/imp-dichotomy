import ImpDichotomy.CSP.PartitionAffineInterpolation
import ImpDichotomy.CSP.MappedNeighborOperations
import ImpDichotomy.CSP.CoreFilledBlockAffine

/-!
# Actual essential-repair interpolation in target block coordinates

Every slot is filled with one literal coordinate repair of the original
tuple. Original-table compatibility gives an actual original row.
Mapped hull paths put its operation values in the actual target filled
block, where the given exact group coordinates give the partition
equations. The arithmetic interpolation theorem thus applies without
assuming the coordinate map commutes with the original operation.
-/

namespace ImpDichotomy.CSP.Relations

open Algebra CoordinateBlocks
open scoped BigOperators

variable {I : Type} [Fintype I] [DecidableEq I]
variable {A B : I → Type} {G : Type} [AddCommGroup G] {m : ℕ}

noncomputable def filledCoordinateFunction
    (S : Set (∀ i,B i)) (seed : ∀ i,B i)
    (chart : ∀ i,FilledBlockCarrier S seed i → G) (Ω : ∀ i,A i → B i)
    (i : I) (x : A i) : G := by
  classical
  exact if hx : Ω i x ∈ coordinateImage (deletionHull S) seed i then chart i ⟨Ω i x,hx⟩ else 0

omit [Fintype I] in
theorem filledCoordinateFunction_eq
    (S : Set (∀ i,B i)) (seed : ∀ i,B i)
    (chart : ∀ i,FilledBlockCarrier S seed i → G) (Ω : ∀ i,A i → B i)
    (i : I) (x : A i) (hx : Ω i x ∈ coordinateImage (deletionHull S) seed i) :
    filledCoordinateFunction S seed chart Ω i x=chart i ⟨Ω i x,hx⟩ := by
  classical
  exact dif_pos hx

omit [Fintype I] in
theorem mapped_boolean_operation_in_component
    (w : ∀ i,(Fin m → A i) → A i) {R : Set (∀ i,A i)} {S : Set (∀ i,B i)}
    (hR : IsSubuniverse (productOperation w) R) (hw : ∀ i,IsIdempotent (w i))
    (Ω : ∀ i,A i → B i) (hΩ : ∀ a ∈ R,mapCoordinates Ω a ∈ S)
    (a : ∀ i,A i) (ha : a∈deletionHull R) (seed : ∀ i,B i)
    (hpath : Reaches (deletionHull S) seed (mapCoordinates Ω a))
    (i : I) (b : A i) (hb : Function.update a i b∈deletionHull R)
    (values : Fin m → A i) (hvalues : ∀ slot,values slot=a i ∨ values slot=b) :
    Ω i (w i values)∈coordinateImage (deletionHull S) seed i :=
  ⟨Function.update (mapCoordinates Ω a) i (Ω i (w i values)),
    hpath.trans (mapped_neighbor_operation_reaches w hR hw Ω hΩ a ha i b hb values hvalues),
    Function.update_self _ _ _⟩

theorem mapped_repair_partition_equation
    (w : ∀ i,(Fin m → A i) → A i) {R : Set (∀ i,A i)} {S : Set (∀ i,B i)}
    (hR : IsSubuniverse (productOperation w) R) (hw : ∀ i,IsIdempotent (w i))
    (Ω : ∀ i,A i → B i) (hΩ : ∀ a ∈ R,mapCoordinates Ω a ∈ S)
    (a b : ∀ i,A i) (ha : a∈deletionHull R)
    (hrepair : ∀ i,Function.update a i (b i)∈R)
    (seed : ∀ i,B i) (hpath : Reaches (deletionHull S) seed (mapCoordinates Ω a))
    (chart : ∀ i,FilledBlockCarrier S seed i → G)
    (hchart : ∀ row : ∀ i,FilledBlockCarrier S seed i,
      filledBlockEmbed row∈S → (∑ i,chart i (row i))=0)
    (choice : Fin m → I) :
    (∑ i,filledCoordinateFunction S seed chart Ω i
      (w i (fun slot => if slot∈partitionSlots choice i then b i else a i)))=0 := by
  classical
  let rows : Fin m → ∀ i,A i := fun slot => Function.update a (choice slot) (b (choice slot))
  have hrows (slot : Fin m) : rows slot∈R := hrepair (choice slot)
  have hargs (i : I) : (fun slot => rows slot i)=
      fun slot => if slot∈partitionSlots choice i then b i else a i := by
    funext slot
    by_cases h : choice slot=i
    · cases h
      simp only [rows,Function.update_self,partitionSlots,Finset.mem_filter,
        Finset.mem_univ,true_and,ite_true]
    · have h' : i ≠ choice slot := Ne.symm h
      simp only [rows,Function.update_of_ne h',partitionSlots,Finset.mem_filter,
        Finset.mem_univ,true_and,if_neg h]
  have hmem (i : I) : Ω i (w i (fun slot => rows slot i))∈coordinateImage (deletionHull S) seed i := by
    apply mapped_boolean_operation_in_component w hR hw Ω hΩ a ha seed hpath i (b i)
      (subset_deletionHull R (hrepair i))
    intro slot
    by_cases h : choice slot=i
    · right
      cases h
      exact Function.update_self _ _ _
    · left
      exact Function.update_of_ne (Ne.symm h) _ _
  let target : ∀ i,FilledBlockCarrier S seed i :=
    fun i => ⟨Ω i (w i (fun slot => rows slot i)),hmem i⟩
  have hzero := hchart target (hΩ (productOperation w rows) (hR rows hrows))
  have heq : (fun i => filledCoordinateFunction S seed chart Ω i
      (w i (fun slot => if slot∈partitionSlots choice i then b i else a i)))=
      fun i => chart i (target i) := by
    funext i
    rw [← hargs i]
    exact filledCoordinateFunction_eq S seed chart Ω i _ (hmem i)
  change (∑ i, (fun i => filledCoordinateFunction S seed chart Ω i
    (w i (fun slot => if slot∈partitionSlots choice i then b i else a i))) i)=0
  rw [heq]
  exact hzero

theorem essential_repair_interpolation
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
    (i j l : I) (hij : i ≠ j) (hil : i ≠ l) (hjl : j ≠ l)
    (p : Fin m) (s : Finset (Fin m)) :
    filledCoordinateFunction S seed chart Ω i
        (w i (fun slot => if slot∈s then b i else a i)) =
      filledCoordinateFunction S seed chart Ω i (a i) +
        s.card • (filledCoordinateFunction S seed chart Ω i (b i)-
          filledCoordinateFunction S seed chart Ω i (a i)) := by
  classical
  let value : I → Finset (Fin m) → G := fun q t =>
    filledCoordinateFunction S seed chart Ω q (w q (fun slot => if slot∈t then b q else a q))
  have hpartition (choice : Fin m → I) : (∑ q,value q (partitionSlots choice q))=0 :=
    mapped_repair_partition_equation w hR (fun q => (hw q).1) Ω hΩ a b ha hrepair seed hpath chart hchart choice
  have hsingleton : ∀ q p r,value q {p}=value q {r} := by
    intro q p r
    apply congrArg (filledCoordinateFunction S seed chart Ω q)
    simpa only [Finset.mem_singleton,oneException] using (hw q).2 (a q) (b q) p r
  have h := partition_interpolation_of_arity_annihilator value hpartition hsingleton
    i j l hij hil hjl p horder s
  have he : value i ∅=filledCoordinateFunction S seed chart Ω i (a i) := by
    dsimp only [value]
    simp only [Finset.notMem_empty,if_false,(hw i).1]
  have hu : value i Finset.univ=filledCoordinateFunction S seed chart Ω i (b i) := by
    dsimp only [value]
    simp only [Finset.mem_univ,if_true,(hw i).1]
  rw [he,hu] at h
  exact h

end ImpDichotomy.CSP.Relations
