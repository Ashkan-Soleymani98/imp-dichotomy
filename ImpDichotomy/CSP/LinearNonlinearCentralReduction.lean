import ImpDichotomy.CSP.LinearNonlinearConsistency
import ImpDichotomy.CSP.LinearNonlinearCommutation
import ImpDichotomy.CSP.StructuralDomainIntersections

/-! # A genuine central step after an algebraic minimal linear restriction

Each literal table is separately subdirect on the given central domains
and on the linear domains. The pinned mixed-intersection argument retains
every value in their intersection. The resulting family is central in
the actual linear-class algebras, with no obstruction-heredity claim and
no minimal-center-intersection assumption.
-/

namespace ImpDichotomy.CSP.ScopedInstance

open Algebra AlgebraicReductions Relations

variable {X D : Type} [DecidableEq X] [Fintype D] [DecidableEq D]
    {r : ℕ} {w : (Fin r → D) → D}

theorem AlgebraicMinimalLinearReduction.central_intersection_nonempty
    {P : ScopedInstance X D} {A H L : ClosedDomains (X := X) w}
    (hL : AlgebraicMinimalLinearReduction P A L) (hH : HasReductionType P .central A H)
    (hr : 2≤r) (hneH : (P.withDomains H.domains).NonemptyDomains) :
    (P.withDomains (H.inter L).domains).NonemptyDomains := by
  intro x hx
  obtain ⟨a,ha⟩:=hneH x hx
  have hCne : (A.relative H x).Nonempty:=⟨⟨a,hH.1 x ha⟩,ha⟩
  obtain ⟨b,hbL,hbH⟩:=((hL.minimal x hx).2.1).inter_center_nonempty hr
    (hL.minimal x hx).1 (hH.2 x hx) hCne
  exact ⟨b.val,Finset.mem_inter.mpr ⟨hbH,hbL⟩⟩

theorem AlgebraicMinimalLinearReduction.central_intersection_type
    {P : ScopedInstance X D} {A H L : ClosedDomains (X := X) w}
    (hL : AlgebraicMinimalLinearReduction P A L) (hH : HasReductionType P .central A H)
    (hw : IsSpecialWeakNearUnanimity w) (hr : 2≤r)
    (hneH : (P.withDomains H.domains).NonemptyDomains) :
    HasReductionType P .central L (H.inter L) := by
  refine ⟨H.inter_subset_right L,?_⟩
  intro x hx
  let f : OperationHom (L.operation x) (A.operation x):={
    toFun:=fun a => ⟨a.val,hL.subset x a.property⟩
    map_operation:=fun _ => Subtype.ext rfl }
  obtain ⟨a,ha⟩:=hL.central_intersection_nonempty hH hr hneH x hx
  have hne : (f ⁻¹' A.relative H x).Nonempty:=
    ⟨⟨a,(Finset.mem_inter.mp ha).2⟩,(Finset.mem_inter.mp ha).1⟩
  have heq : L.relative (H.inter L) x=f ⁻¹' A.relative H x := by
    ext b
    exact ⟨fun hb => (Finset.mem_inter.mp hb).1,
      fun hb => Finset.mem_inter.mpr ⟨hb,b.property⟩⟩
  rw [heq]
  exact (hH.2 x hx).preimage_of_nonempty f
    (restrictedOperation_isSpecialWeakNearUnanimity (L.closed x) hw) hne

theorem AlgebraicMinimalLinearReduction.central_intersection_oneConsistent
    {P : ScopedInstance X D} {A H L : ClosedDomains (X := X) w}
    (hL : AlgebraicMinimalLinearReduction P A L) (hH : HasReductionType P .central A H)
    (hw : IsSpecialWeakNearUnanimity w) (hr : 2≤r)
    (htables : ∀ c∈P.constraints,IsSubuniverse (powerOperation w) (c.table : Set (c.scope → D)))
    (honeH : (P.withDomains H.domains).IsOneConsistent)
    (honeL : (P.withDomains L.domains).IsOneConsistent) :
    (P.withDomains (H.inter L).domains).IsOneConsistent := by
  intro c hc root a ha
  let Ac:=A.copy (fun i : c.scope => i.val)
  let Hc:=H.copy (fun i : c.scope => i.val)
  let Lc:=L.copy (fun i : c.scope => i.val)
  let R:=Ac.liftedRelation (c.table : Set (c.scope → D))
  have hR : IsSubuniverse (Relations.productOperation (fun i => Ac.operation i)) R:=
    Ac.liftedRelation_closed (htables c hc)
  have hCsd : ∀ i,∀ b∈Ac.relative Hc i,∃ row∈R,
      (∀ j,row j∈Ac.relative Hc j) ∧ row i=b := by
    intro i b hb
    obtain ⟨u,hu,hud,hui⟩:=honeH c hc i b.val hb
    let row : ∀ j,(Ac.domains j : Set D):=fun j => ⟨u j,hH.1 j.val (hud j)⟩
    exact ⟨row,hu,hud,Subtype.ext hui⟩
  have hLsd : ∀ i,∀ b∈Ac.relative Lc i,∃ row∈R,
      (∀ j,row j∈Ac.relative Lc j) ∧ row i=b := by
    intro i b hb
    obtain ⟨u,hu,hud,hui⟩:=honeL c hc i b.val hb
    let row : ∀ j,(Ac.domains j : Set D):=fun j => ⟨u j,hL.subset j.val (hud j)⟩
    exact ⟨row,hu,hud,Subtype.ext hui⟩
  let a' : (Ac.domains root : Set D):=⟨a,hH.1 root.val (Finset.mem_inter.mp ha).1⟩
  obtain ⟨row,hrow,hrowHL,hroot⟩:=central_linear_subdirect_intersection
    (fun i => Ac.operation i)
    (fun i => restrictedOperation_isSpecialWeakNearUnanimity (Ac.closed i) hw)
    hr hR (fun i => Ac.relative Hc i) (fun i => Ac.relative Lc i)
    (fun i => hH.2 i.val (P.scopes_subset c hc i.property))
    (fun i => (hL.minimal i.val (P.scopes_subset c hc i.property)).2.1)
    hCsd hLsd root a' ⟨(Finset.mem_inter.mp ha).1,(Finset.mem_inter.mp ha).2⟩
  exact ⟨fun i => (row i).val,hrow,fun i => Finset.mem_inter.mpr (hrowHL i),
    congrArg Subtype.val hroot⟩

theorem AlgebraicMinimalLinearReduction.central_commutation
    {P : ScopedInstance X D} {A H L : ClosedDomains (X := X) w}
    (hL : AlgebraicMinimalLinearReduction P A L) (hH : HasReductionType P .central A H)
    (hw : IsSpecialWeakNearUnanimity w) (hr : 2≤r)
    (htables : ∀ c∈P.constraints,IsSubuniverse (powerOperation w) (c.table : Set (c.scope → D)))
    (honeA : (P.withDomains A.domains).IsOneConsistent)
    (honeH : (P.withDomains H.domains).IsOneConsistent)
    (hneH : (P.withDomains H.domains).NonemptyDomains)
    (hLfeasible : ∀ c∈P.constraints,∃ u∈c.table,c.Admissible L.domains u) :
    HasReductionType P .central L (H.inter L) ∧
      (P.withDomains (H.inter L).domains).IsOneConsistent ∧
      (P.withDomains (H.inter L).domains).NonemptyDomains :=
  ⟨hL.central_intersection_type hH hw hr hneH,
    hL.central_intersection_oneConsistent hH hw hr htables honeH
      (hL.oneConsistent_of_feasible hr honeA htables hLfeasible),
    hL.central_intersection_nonempty hH hr hneH⟩

end ImpDichotomy.CSP.ScopedInstance
