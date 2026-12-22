import ImpDichotomy.CSP.OriginalBlockPCExclusion
import ImpDichotomy.CSP.CoordinateIndexRenaming

/-! # PC-coordinate exclusion on actual finite argument types -/

namespace ImpDichotomy.CSP.Relations

open Algebra CoordinateBlocks

theorem finite_original_key_coordinate_not_polynomiallyComplete
    {I : Type} [Fintype I] [DecidableEq I] {A : I → Type} [∀ i,Finite (A i)]
    {k : ℕ} {R : Set (∀ i,A i)} {α : ∀ i,A i}
    (w : ∀ i,(Fin k → A i) → A i) (hw : ∀ i,IsSpecialWeakNearUnanimity (w i))
    (hk : 3 ≤ k) (hn : 3 ≤ Fintype.card I) (hR : IsSubuniverse (productOperation w) R)
    (hsub : IsSubdirectRelation R) (hα : IsKeyTuple R α)
    (hαessential : IsEssentialTuple R α)
    (hunique : ∀ i,∀ a ∈ R,∀ b ∈ R,(∀ l,l≠i → a l=b l) → a i=b i)
    (i : I) : ¬PolynomiallyComplete (w i) := by
  classical
  let e : I≃Fin (Fintype.card I) := Fintype.equivFin I
  let E := Equiv.piCongrLeft' A e
  have hkey := IndexRenaming.keyTuple e hα
  have hessential : IsEssentialTuple (IndexRenaming.relation R e) (E α) := by
    refine ⟨hkey.1,?_⟩
    intro j
    obtain ⟨b,hb⟩ := hαessential.2 (e.symm j)
    exact ⟨b,(IndexRenaming.fiber_iff e α j b).mpr hb⟩
  have huniqueN (j : Fin (Fintype.card I))
      (a : ∀ j,A (e.symm j)) (ha : a∈IndexRenaming.relation R e)
      (b : ∀ j,A (e.symm j)) (hb : b∈IndexRenaming.relation R e)
      (hab : ∀ l,l≠j → a l=b l) : a j=b j := by
    obtain ⟨old,hold,rfl⟩ := ha
    obtain ⟨new,hnew,rfl⟩ := hb
    apply hunique (e.symm j) old hold new hnew
    intro l hli
    have hne : e l ≠ j := by
      intro h
      exact hli ((e.symm_apply_apply l).symm.trans (congrArg e.symm h))
    have h := hab (e l) hne
    change old (e.symm (e l))=new (e.symm (e l)) at h
    exact Eq.mp (congrArg (fun t => old t=new t) (e.symm_apply_apply l)) h
  let property : I → Prop := fun j => ¬PolynomiallyComplete (w j)
  have hall : ∀ j : Fin (Fintype.card I),property (e.symm j) := fun j =>
    original_key_coordinate_not_polynomiallyComplete (fun l => w (e.symm l))
      (fun l => hw (e.symm l)) hk hn (IndexRenaming.relation_closed w hR e)
      (IndexRenaming.relation_subdirect hsub e) hkey hessential huniqueN j
  exact Eq.mp (congrArg property (e.symm_apply_apply i)) (hall (e i))

end ImpDichotomy.CSP.Relations
