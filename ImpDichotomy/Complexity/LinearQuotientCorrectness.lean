import ImpDichotomy.Complexity.MachineLinearQuotient
import ImpDichotomy.Complexity.LinearKernelCodesCorrectness
import ImpDichotomy.CSP.BoundedScopedArity

/-! # Exact current admissible-table image semantics of the quotient writer -/

namespace ImpDichotomy.Complexity.LinearQuotientMachine

open Algorithm Algebra

variable {D : Type} [Fintype D] [DecidableEq D] {m n : ℕ}

theorem row_canonical (w : (Fin m → D) → D) (S : Finset (Fin n)) (a : S → D)
    (domains : CSP.Domains (Fin n) D) :
    row w (ScopedTableMachine.tupleData S a,(ScopedTableMachine.scopeData S,List.ofFn domains))=
      ScopedTableMachine.tupleData S (fun x => LinearKernelCodeMachine.block w (domains x.val) (a x)) := by
  let xs := finiteScopeEnumeration S
  have hv : List.ofFn (fun i : Fin xs.length => a (xs.get i))=ScopedTableMachine.tupleData S a := by
    simpa only [List.get_eq_getElem] using List.ofFn_getElem_eq_map xs a
  have hs : List.ofFn (fun i : Fin xs.length => (xs.get i).val.val)=ScopedTableMachine.scopeData S := by
    simpa only [List.get_eq_getElem] using List.ofFn_getElem_eq_map xs (fun x => x.val.val)
  rw [←hv,row,RationalRowMachine.mapFrom_ofFn]
  have he : (fun i : Fin xs.length => entry w (a (xs.get i),(0+i.val,(ScopedTableMachine.scopeData S,List.ofFn domains))))=
      (fun i : Fin xs.length => LinearKernelCodeMachine.block w (domains (xs.get i).val) (a (xs.get i))) := by
    funext i
    simp only [entry,Nat.zero_add]
    change LinearKernelCodeMachine.block w (DomainTableMachine.lookup ((ScopedTableMachine.scopeData S)[i.val]?.getD 0,List.ofFn domains))
      (a (xs.get i))=_
    rw [←hs,List.getElem?_ofFn,dif_pos i.isLt,Option.getD_some,DomainTableMachine.lookup_ofFn]
  rw [he]
  simpa only [List.get_eq_getElem] using List.ofFn_getElem_eq_map xs
    (fun x => LinearKernelCodeMachine.block w (domains x.val) (a x))

noncomputable def quotientConstraint (w : (Fin m → D) → D) (domains : CSP.Domains (Fin n) D)
    (c : CSP.ScopedConstraint (Fin n) D) : CSP.ScopedConstraint (Fin n) (Finset D) where
  scope := c.scope
  table := (c.admissibleTable domains).image (fun a x => LinearKernelCodeMachine.block w (domains x.val) (a x))

theorem constraint_represents (w : (Fin m → D) → D) (domains : CSP.Domains (Fin n) D)
    (c : CSP.ScopedConstraint (Fin n) D) (raw : ScopedTableMachine.ConstraintData (D := D))
    (hraw : ScopedTableMachine.Represents c raw) :
    ScopedTableMachine.Represents (quotientConstraint w domains c) (constraint w (raw,List.ofFn domains)) := by
  refine ⟨hraw.1,?_⟩
  intro out
  change out∈rows w (raw,List.ofFn domains) ↔ _
  rw [rows,List.mem_map]
  constructor
  · rintro ⟨values,hvalues,hout⟩
    obtain ⟨hvalues,hcheck⟩:=List.mem_filter.mp hvalues
    obtain ⟨a,ha,rfl⟩:=(hraw.2 values).mp hvalues
    have hadm : c.Admissible domains a := (ScopedTableMachine.check_scoped c domains a).mp
      (by simpa only [ScopedProjectionMachine.admissible,hraw.1] using hcheck)
    refine ⟨fun x => LinearKernelCodeMachine.block w (domains x.val) (a x),?_,?_⟩
    · exact Finset.mem_image.mpr ⟨a,(c.mem_admissibleTable domains a).mpr ⟨ha,hadm⟩,rfl⟩
    · rw [hraw.1,row_canonical] at hout
      exact hout
  · rintro ⟨b,hb,hout⟩
    obtain ⟨a,ha,rfl⟩:=Finset.mem_image.mp hb
    obtain ⟨hatable,hadm⟩:=(c.mem_admissibleTable domains a).mp ha
    refine ⟨ScopedTableMachine.tupleData c.scope a,List.mem_filter.mpr ⟨(hraw.2 _).mpr ⟨a,hatable,rfl⟩,?_⟩,?_⟩
    · simpa only [ScopedProjectionMachine.admissible,hraw.1] using (ScopedTableMachine.check_scoped c domains a).mpr hadm
    · rw [hraw.1,row_canonical]
      exact hout

theorem constraints_represents (w : (Fin m → D) → D) (domains : CSP.Domains (Fin n) D)
    (cs : List (CSP.ScopedConstraint (Fin n) D)) (raw : List (ScopedTableMachine.ConstraintData (D := D)))
    (hraw : List.Forall₂ ScopedTableMachine.Represents cs raw) :
    List.Forall₂ ScopedTableMachine.Represents (cs.map (quotientConstraint w domains))
      (raw.map (fun c => constraint w (c,List.ofFn domains))) := by
  induction hraw with
  | nil => exact .nil
  | @cons c raw cs raws hc hcs ih => exact .cons (constraint_represents w domains c raw hc) ih

noncomputable def quotientInstance (w : (Fin m → D) → D) (P : CSP.ScopedInstance (Fin n) D) :
    CSP.ScopedInstance (Fin n) (Finset D) where
  vars := P.vars
  domains x := LinearKernelCodeMachine.quotientDomain w (P.domains x)
  constraints := P.constraints.map (quotientConstraint w P.domains)
  scopes_subset := by
    intro c hc
    obtain ⟨source,hs,rfl⟩:=List.mem_map.mp hc
    exact P.scopes_subset source hs

theorem quotient_represents (w : (Fin m → D) → D) (P : CSP.ScopedInstance (Fin n) D)
    (raw : ScopedInstanceMachine.Data (D := D)) (hraw : ScopedInstanceMachine.Represents P raw) :
    ScopedInstanceMachine.Represents (quotientInstance w P) (quotient w raw) := by
  refine ⟨hraw.1,?_,?_⟩
  · change raw.2.1.map (LinearKernelCodeMachine.quotientDomain w)=List.ofFn _
    rw [hraw.2.1,List.map_ofFn]
    rfl
  · change List.Forall₂ ScopedTableMachine.Represents (P.constraints.map (quotientConstraint w P.domains))
      (raw.2.2.map (fun c => constraint w (c,raw.2.1)))
    rw [hraw.2.1]
    exact constraints_represents w P.domains P.constraints raw.2.2 hraw.2.2

theorem quotient_boundedArity (w : (Fin m → D) → D) (P : CSP.ScopedInstance (Fin n) D) {R : ℕ}
    (h : P.BoundedArity R) : (quotientInstance w P).BoundedArity R := by
  intro c hc
  obtain ⟨source,hs,rfl⟩:=List.mem_map.mp hc
  exact h source hs

end ImpDichotomy.Complexity.LinearQuotientMachine
