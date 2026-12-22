import ImpDichotomy.CSP.RepairPointedValues

/-!
# Pointed readback for actual neighboring filled-hull tuples

Choose two distinct other coordinates. Repair the first tuple at one
and the second tuple at the other. Applying the original WNU to these
two actual rows gives another actual row. Forward and reverse repair
interpolation identify every group coordinate except the selected one;
the two zero-sum equations identify that last coordinate. This proves
the pointed conclusion of arXiv:1501.04597v2, Corollary 9.8 without
assuming the retraction is an operation homomorphism.
-/

namespace ImpDichotomy.CSP.Relations

open Algebra CoordinateBlocks
open scoped BigOperators

variable {I : Type} [Fintype I] [DecidableEq I]
variable {A B : I → Type} {G : Type} [AddCommGroup G] {m : ℕ}

theorem hull_neighbor_pointed_coordinate
    (w : ∀ i,(Fin m → A i) → A i) {R : Set (∀ i,A i)} {S : Set (∀ i,B i)}
    (hR : IsSubuniverse (productOperation w) R) (hw : ∀ i,IsWeakNearUnanimity (w i))
    (Ω : ∀ i,A i → B i) (hΩ : ∀ a ∈ R,mapCoordinates Ω a ∈ S)
    (a : ∀ i,A i) (ha : a∈deletionHull R) (i : I) (c : A i)
    (hb : Function.update a i c∈deletionHull R)
    (seed : ∀ i,B i) (hpath : Reaches (deletionHull S) seed (mapCoordinates Ω a))
    (chart : ∀ i,FilledBlockCarrier S seed i → G)
    (hchart : ∀ row : ∀ i,FilledBlockCarrier S seed i,
      filledBlockEmbed row∈S → (∑ i,chart i (row i))=0)
    (horder : ∀ x : G,(m-1) • x=0)
    (j l : I) (hij : i ≠ j) (hil : i ≠ l) (hjl : j ≠ l) (p : Fin m) :
    filledCoordinateFunction S seed chart Ω i (pointed (w i) p (a i) c)=
      filledCoordinateFunction S seed chart Ω i c := by
  classical
  let β := Function.update a i c
  let ar := hullRepairValues a ha
  let br := hullRepairValues β hb
  let u := Function.update a j (ar j)
  let v := Function.update β l (br l)
  have hu : u∈R := hullRepairValues_mem a ha j
  have hv : v∈R := hullRepairValues_mem β hb l
  have hβpath : Reaches (deletionHull R) a β :=
    Relation.ReflTransGen.single ⟨ha,hb,i,c,rfl⟩
  have hupath : Reaches (deletionHull R) a u :=
    Relation.ReflTransGen.single ⟨ha,subset_deletionHull R hu,j,ar j,rfl⟩
  have hvpath : Reaches (deletionHull R) a v :=
    hβpath.trans (Relation.ReflTransGen.single ⟨hb,subset_deletionHull R hv,l,br l,rfl⟩)
  have hβtarget : Reaches (deletionHull S) seed (mapCoordinates Ω β) :=
    hpath.trans (maps_filledHullPath Ω hΩ hβpath)
  have hvtarget : Reaches (deletionHull S) seed (mapCoordinates Ω v) :=
    hpath.trans (maps_filledHullPath Ω hΩ hvpath)
  let rows : Fin m → ∀ q,A q := fun slot => if slot=p then v else u
  have hrows (slot : Fin m) : rows slot∈R := by
    dsimp only [rows]
    split_ifs <;> assumption
  have hrowpaths (slot : Fin m) : Reaches (deletionHull R) a (rows slot) := by
    dsimp only [rows]
    split_ifs <;> assumption
  let out := productOperation w rows
  have hout : out∈R := hR rows hrows
  have houtpath : Reaches (deletionHull S) seed (mapCoordinates Ω out) :=
    hpath.trans (maps_filledHullPath Ω hΩ
      (component_closed w (deletionHull_closed w hR) (fun q => (hw q).1) a ha rows hrowpaths))
  let χ := filledCoordinateFunction S seed chart Ω
  have houtzero : (∑ q,χ q (out q))=0 :=
    mapped_component_row_chart_zero Ω hΩ seed chart hchart out hout houtpath
  have hvzero : (∑ q,χ q (v q))=0 :=
    mapped_component_row_chart_zero Ω hΩ seed chart hchart v hv hvtarget
  have hargsj : (fun slot => rows slot j)=oneException (ar j) (a j) p := by
    funext slot
    by_cases hsp : slot=p <;>
      simp [rows,u,v,β,oneException,hsp,hjl,Ne.symm hij]
  have hargsl : (fun slot => rows slot l)=oneException (β l) (br l) p := by
    funext slot
    by_cases hsp : slot=p <;>
      simp [rows,u,v,β,oneException,hsp,Ne.symm hjl,Ne.symm hil]
  have houtside (q : I) (hqi : q ≠ i) : χ q (out q)=χ q (v q) := by
    by_cases hqj : q=j
    · subst q
      have h := essential_repair_pointed_reverse w hR hw Ω hΩ a ar ha
        (hullRepairValues_mem a ha) seed hpath chart hchart horder
        j i l (Ne.symm hij) hjl hil p
      change χ j (pointed (w j) p (ar j) (a j))=χ j (a j) at h
      change χ j (w j (fun slot => rows slot j))=χ j (v j)
      rw [hargsj]
      change χ j (pointed (w j) p (ar j) (a j))=χ j (v j)
      rw [h]
      congr 1
      simp [v,β,hjl,Ne.symm hij]
    · by_cases hql : q=l
      · subst q
        have h := essential_repair_pointed_forward w hR hw Ω hΩ β br hb
          (hullRepairValues_mem β hb) seed hβtarget chart hchart horder
          l i j (Ne.symm hil) (Ne.symm hjl) hij p
        change χ l (pointed (w l) p (β l) (br l))=χ l (br l) at h
        change χ l (w l (fun slot => rows slot l))=χ l (v l)
        rw [hargsl]
        change χ l (pointed (w l) p (β l) (br l))=χ l (v l)
        rw [h]
        simp only [v,Function.update_self]
      · have hargs : (fun slot => rows slot q)=fun _ => a q := by
          funext slot
          by_cases hsp : slot=p <;> simp [rows,u,v,β,hsp,hqj,hql,hqi]
        change χ q (w q (fun slot => rows slot q))=χ q (v q)
        rw [hargs,(hw q).1]
        congr 1
        simp [v,β,hql,hqi]
  have hdiff : (∑ q, (χ q (out q)-χ q (v q)))=0 := by
    rw [Finset.sum_sub_distrib,houtzero,hvzero,sub_self]
  have hsingle : (∑ q, (χ q (out q)-χ q (v q)))=χ i (out i)-χ i (v i) := by
    apply Finset.sum_eq_single i
    · intro q _ hqi
      exact sub_eq_zero.mpr (houtside q hqi)
    · intro hi
      exact False.elim (hi (Finset.mem_univ i))
  rw [hsingle] at hdiff
  have heq := sub_eq_zero.mp hdiff
  have hargsi : (fun slot => rows slot i)=oneException (a i) c p := by
    funext slot
    by_cases hsp : slot=p <;>
      simp [rows,u,v,β,oneException,hsp,hij,hil]
  change χ i (w i (fun slot => rows slot i))=χ i (v i) at heq
  rw [hargsi] at heq
  simpa only [v,β,Function.update_of_ne hil,Function.update_self] using heq

theorem hull_neighbor_pointed
    (w : ∀ i,(Fin m → A i) → A i) {R : Set (∀ i,A i)} {S : Set (∀ i,B i)}
    (hR : IsSubuniverse (productOperation w) R) (hw : ∀ i,IsWeakNearUnanimity (w i))
    (Ω : ∀ i,A i → B i) (hΩ : ∀ a ∈ R,mapCoordinates Ω a ∈ S)
    (a : ∀ i,A i) (ha : a∈deletionHull R) (i : I) (c : A i)
    (hb : Function.update a i c∈deletionHull R)
    (seed : ∀ i,B i) (hpath : Reaches (deletionHull S) seed (mapCoordinates Ω a))
    (chart : ∀ i,FilledBlockCarrier S seed i → G)
    (hchart : ∀ row : ∀ i,FilledBlockCarrier S seed i,
      filledBlockEmbed row∈S → (∑ i,chart i (row i))=0)
    (hinj : Function.Injective (chart i)) (horder : ∀ x : G,(m-1) • x=0)
    (j l : I) (hij : i ≠ j) (hil : i ≠ l) (hjl : j ≠ l) (p : Fin m) :
    Ω i (pointed (w i) p (a i) c)=Ω i c := by
  have h := hull_neighbor_pointed_coordinate w hR hw Ω hΩ a ha i c hb
    seed hpath chart hchart horder j l hij hil hjl p
  have hleft : Ω i (pointed (w i) p (a i) c)∈coordinateImage (deletionHull S) seed i := by
    apply mapped_boolean_operation_in_component w hR (fun q => (hw q).1) Ω hΩ
      a ha seed hpath i c hb
    intro slot
    unfold oneException
    split_ifs
    · exact Or.inr rfl
    · exact Or.inl rfl
  have hright : Ω i c∈coordinateImage (deletionHull S) seed i := by
    refine ⟨mapCoordinates Ω (Function.update a i c),?_,?_⟩
    · exact hpath.trans (maps_filledHullPath Ω hΩ (Relation.ReflTransGen.single ⟨ha,hb,i,c,rfl⟩))
    · exact congrArg (Ω i) (Function.update_self _ _ _)
  rw [filledCoordinateFunction_eq S seed chart Ω i _ hleft,
    filledCoordinateFunction_eq S seed chart Ω i _ hright] at h
  exact congrArg Subtype.val (hinj h)

end ImpDichotomy.CSP.Relations
