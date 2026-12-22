import ImpDichotomy.CSP.NonemptyStructuralProjections
import ImpDichotomy.CSP.StructuralHomFamilies

/-!
# Central and linear restrictions commute in each supported fiber

On the actual compatible relation algebra, a jointly feasible central
family pulls back to a center even when its coordinate maps are not onto.
A linear family pulls back along arbitrary homomorphisms. Their nonempty
pullbacks intersect. Applying this to a pinned relation proves subdirect
intersection whenever the two restrictions are separately subdirect.
No minimality of their intersection or absence of centers is asserted.
-/

namespace ImpDichotomy.CSP.AlgebraicReductions

open Algebra Relations

variable {D I : Type} [Fintype D] [Fintype I] {A : I → Type}
    [∀ i,Fintype (A i)] {r : ℕ}

theorem central_linear_hom_joint_nonempty
    {w : (Fin r → D) → D} (hw : IsSpecialWeakNearUnanimity w) (hr : 2≤r)
    (v : ∀ i,(Fin r → A i) → A i) (f : ∀ i,OperationHom w (v i))
    (C L : ∀ i,Set (A i)) (hC : ∀ i,IsCenter (v i) (C i))
    (hL : ∀ i,IsLinearSubuniverse (v i) (L i))
    (hCne : ∃ d,∀ i,f i d∈C i) (hLne : ∃ d,∀ i,f i d∈L i) :
    ∃ d,(∀ i,f i d∈C i) ∧ ∀ i,f i d∈L i := by
  have hc:=center_hom_family_preimage_of_joint_nonempty hw v f C hC hCne
  have hl:=linear_hom_family_preimage hr v f L hL
  exact structural_different_types_intersect hw hr (kindA := .central) (kindB := .linear)
    hc hCne hl hLne (by decide)

theorem central_linear_relation_joint_nonempty
    (v : ∀ i,(Fin r → A i) → A i) (hv : ∀ i,IsSpecialWeakNearUnanimity (v i))
    (hr : 2≤r) {R : Set (∀ i,A i)}
    (hR : IsSubuniverse (Relations.productOperation v) R)
    (C L : ∀ i,Set (A i)) (hC : ∀ i,IsCenter (v i) (C i))
    (hL : ∀ i,IsLinearSubuniverse (v i) (L i))
    (hCne : ∃ row∈R,∀ i,row i∈C i) (hLne : ∃ row∈R,∀ i,row i∈L i) :
    ∃ row∈R,(∀ i,row i∈C i) ∧ ∀ i,row i∈L i := by
  classical
  letI : Fintype R:=Fintype.ofFinite R
  have hwR:=restrictedOperation_isSpecialWeakNearUnanimity hR (productOperation_special v hv)
  obtain ⟨c,hc,hcC⟩:=hCne
  obtain ⟨l,hl,hlL⟩:=hLne
  obtain ⟨row,hrowC,hrowL⟩:=central_linear_hom_joint_nonempty hwR hr v
    (relationCoordinateHom v hR) C L hC hL ⟨⟨c,hc⟩,hcC⟩ ⟨⟨l,hl⟩,hlL⟩
  exact ⟨row.val,row.property,hrowC,hrowL⟩

theorem central_linear_subdirect_intersection
    (v : ∀ i,(Fin r → A i) → A i) (hv : ∀ i,IsSpecialWeakNearUnanimity (v i))
    (hr : 2≤r) {R : Set (∀ i,A i)}
    (hR : IsSubuniverse (Relations.productOperation v) R)
    (C L : ∀ i,Set (A i)) (hC : ∀ i,IsCenter (v i) (C i))
    (hL : ∀ i,IsLinearSubuniverse (v i) (L i))
    (hCsd : ∀ root,∀ a∈C root,∃ row∈R,(∀ i,row i∈C i) ∧ row root=a)
    (hLsd : ∀ root,∀ a∈L root,∃ row∈R,(∀ i,row i∈L i) ∧ row root=a) :
    ∀ root,∀ a∈C root∩L root,∃ row∈R,(∀ i,row i∈C i∩L i) ∧ row root=a := by
  intro root a ha
  let P : Set (∀ i,A i):={row | row∈R ∧ row root=a}
  have hP : IsSubuniverse (Relations.productOperation v) P := by
    intro rows hrows
    refine ⟨hR rows (fun j => (hrows j).1),?_⟩
    change v root (fun j => rows j root)=a
    rw [show (fun j => rows j root)=(fun _ => a) from funext (fun j => (hrows j).2)]
    exact (hv root).1.1 a
  obtain ⟨c,hc,hcC,hca⟩:=hCsd root a ha.1
  obtain ⟨l,hl,hlL,hla⟩:=hLsd root a ha.2
  obtain ⟨row,hrow,hrowC,hrowL⟩:=central_linear_relation_joint_nonempty v hv hr hP C L hC hL
    ⟨c,⟨hc,hca⟩,hcC⟩ ⟨l,⟨hl,hla⟩,hlL⟩
  exact ⟨row,hrow.1,fun i => ⟨hrowC i,hrowL i⟩,hrow.2⟩

end ImpDichotomy.CSP.AlgebraicReductions
