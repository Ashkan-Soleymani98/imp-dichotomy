import ImpDichotomy.Complexity.MachineScopedDomainRestore
import ImpDichotomy.Complexity.ScopedPaletteCorrectness

/-! # Exact source withDomains semantics of active-domain restoration -/

namespace ImpDichotomy.Complexity.ScopedDomainRestoreMachine

open Algorithm

variable {D : Type} [Fintype D] [DecidableEq D] {n : ℕ}

omit [Fintype D] [DecidableEq D] in
theorem indexOf_scopeData (S : Finset (Fin n)) (x : S) :
    ListIndexOfMachine.indexOf (ScopedTableMachine.scopeData S,x.val.val)=(true,(finiteScopeIndex S x).val) := by
  let i : Fin (ScopedTableMachine.scopeData S).length :=
    ⟨(finiteScopeIndex S x).val,by simpa only [ScopedTableMachine.scopeData,List.length_map,finiteScopeEnumeration_length] using (finiteScopeIndex S x).isLt⟩
  have hi : (ScopedTableMachine.scopeData S).get i=x.val.val := by
    simp only [ScopedTableMachine.scopeData,List.get_eq_getElem,List.getElem_map]
    change ((finiteScopeIndex S).symm (finiteScopeIndex S x)).val.val=x.val.val
    rw [Equiv.symm_apply_apply]
  rw [←hi,ListIndexOfMachine.indexOf_get _ (ScopedPaletteMachine.scopeData_nodup S) i]

def restoredDomains (P : CSP.ScopedInstance (Fin n) D) (B : CSP.Domains (Fin P.vars.card) D) : CSP.Domains (Fin n) D :=
  fun x => if hx : x∈P.vars then B (finiteScopeIndex P.vars ⟨x,hx⟩) else P.domains x

omit [Fintype D] [DecidableEq D] in
theorem restoredDomains_inactive (P : CSP.ScopedInstance (Fin n) D) (B : CSP.Domains (Fin P.vars.card) D)
    (x : Fin n) (hx : x∉P.vars) : restoredDomains P B x=P.domains x := by
  simp only [restoredDomains,dif_neg hx]

omit [Fintype D] [DecidableEq D] in
theorem entry_canonical (P : CSP.ScopedInstance (Fin n) D) (B : CSP.Domains (Fin P.vars.card) D) (x : Fin n) :
    entry (P.domains x,(x.val,(ScopedTableMachine.scopeData P.vars,List.ofFn B)))=restoredDomains P B x := by
  by_cases hx : x∈P.vars
  · have hf := indexOf_scopeData P.vars ⟨x,hx⟩
    change (if (ListIndexOfMachine.indexOf (ScopedTableMachine.scopeData P.vars,x.val)).1 then
      DomainTableMachine.lookup ((ListIndexOfMachine.indexOf (ScopedTableMachine.scopeData P.vars,x.val)).2,List.ofFn B) else P.domains x)=_
    rw [hf]
    simp only [if_true,DomainTableMachine.lookup_ofFn,restoredDomains,dif_pos hx]
  · have hnot : x.val∉ScopedTableMachine.scopeData P.vars := by
      intro h
      obtain ⟨y,hy,he⟩:=(PartitionAssignedVariablesMachine.mem_scopeData P.vars x.val).mp h
      exact hx ((Fin.ext he : y=x) ▸ hy)
    change (if (ListIndexOfMachine.indexOf (ScopedTableMachine.scopeData P.vars,x.val)).1 then
      DomainTableMachine.lookup ((ListIndexOfMachine.indexOf (ScopedTableMachine.scopeData P.vars,x.val)).2,List.ofFn B) else P.domains x)=_
    rw [ListIndexOfMachine.indexOf_absent _ _ hnot]
    simp only [Bool.false_eq_true,if_false,restoredDomains,dif_neg hx]

theorem domains_canonical (P : CSP.ScopedInstance (Fin n) D) (B : CSP.Domains (Fin P.vars.card) D) :
    domains (List.ofFn P.domains,(ScopedTableMachine.scopeData P.vars,List.ofFn B))=List.ofFn (restoredDomains P B) := by
  rw [domains,RationalRowMachine.mapFrom_ofFn]
  apply congrArg List.ofFn
  funext x
  simpa only [Nat.zero_add] using entry_canonical P B x

theorem restore_represents (P : CSP.ScopedInstance (Fin n) D) (raw : ScopedInstanceMachine.Data (D := D))
    (hraw : ScopedInstanceMachine.Represents P raw) (B : CSP.Domains (Fin P.vars.card) D) :
    ScopedInstanceMachine.Represents (P.withDomains (restoredDomains P B)) (restore (raw,List.ofFn B)) := by
  refine ⟨hraw.1,?_,hraw.2.2⟩
  change domains (raw.2.1,(ScopedPaletteMachine.activeIndices raw,List.ofFn B))=List.ofFn (restoredDomains P B)
  rw [hraw.2.1,ScopedPaletteMachine.activeIndices_represents P raw hraw,domains_canonical]

omit [Fintype D] [DecidableEq D] in
theorem domains_length (data : List (Finset D) × Context (D := D)) : (domains data).length=data.1.length := by
  have h := RationalRowMachine.mapFrom_ofFn entry data.2 0 data.1.length data.1.get
  rw [List.ofFn_get] at h
  rw [domains,h,List.length_ofFn]

theorem restore_domain_length (data : ScopedInstanceMachine.Data (D := D) × List (Finset D)) :
    (restore data).2.1.length=data.1.2.1.length := domains_length _

end ImpDichotomy.Complexity.ScopedDomainRestoreMachine
