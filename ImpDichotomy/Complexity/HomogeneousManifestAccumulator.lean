import ImpDichotomy.Complexity.MachineHomogeneousManifestForward
import ImpDichotomy.Complexity.HomogeneousCircuitCoding

/-! # Exact accumulation performed by the emitted ADD/SCALE gate pairs -/

namespace ImpDichotomy.Complexity.HomogeneousManifestAccumulator

open HomogeneousManifestForwardMachine HomogeneousExpansionMachine HomogeneousCircuitMachine

abbrev TermData := BinaryInput.Unbounded.TermData

theorem lookup_append_left (a b : List Row) (i : ℕ) (hi : i< a.length) :
    lookupRow (a++b,i)=lookupRow (a,i) := by
  unfold lookupRow
  rw [List.getElem?_append_left hi]

@[simp] theorem lookup_append_last (rows : List Row) (a : Row) : lookupRow (rows++[a],rows.length)=a := by
  unfold lookupRow
  rw [List.getElem?_append_right (Nat.le_refl _),Nat.sub_self]
  rfl

theorem entry_run {w : ℕ} (leaves : Catalogue) (i : ℕ) (t : TermData) (rows : List Row)
    (input monomial total : Fin w → ℚ)
    (hlen : rows.length=1+leaves.length+2*i+1)
    (hmon : lookupRow (rows,leafReference (t.2,leaves))=RationalRowMachine.canonicalRow monomial)
    (hsum : lookupRow (rows,1+leaves.length+2*i)=RationalRowMachine.canonicalRow total) :
    run ((entry (t,(i,leaves))).map prepareGate) rows=
      rows++[RationalRowMachine.canonicalRow (fun j => t.1.value*monomial j),
        RationalRowMachine.canonicalRow (fun j => total j+t.1.value*monomial j)] := by
  have hp : 1+leaves.length+2*i< rows.length := by omega
  have hs : 1+leaves.length+2*i+1=rows.length := hlen.symm
  simp only [entry,List.map_cons,List.map_nil,run,FoldMachine.fold_cons,FoldMachine.fold_nil,step,
    prepareGate,decide_false,Bool.not_false,decide_true,Bool.not_true,evaluateGate,Bool.false_eq_true,
    ↓reduceIte,firstRow,secondRow,Nat.one_ne_zero]
  rw [hmon,scaleRows_canonical]
  rw [lookup_append_left _ _ _ hp,hsum,hs,lookup_append_last,addRows_canonical]
  rw [List.append_assoc]
  rfl

def sumValues {w : ℕ} (value : TermData → Fin w → ℚ) (terms : List TermData) : Fin w → ℚ :=
  (terms.map (fun t => fun j => t.1.value*value t j)).sum

theorem run_entries {w : ℕ} (leaves : Catalogue) (terms : List TermData)
    (value : TermData → Fin w → ℚ) (initial rows : List Row) (start : ℕ) (total : Fin w → ℚ)
    (hinitial : initial.length=1+leaves.length)
    (hprefix : ∃ tail,rows=initial++tail)
    (hrows : rows.length=1+leaves.length+2*start+1)
    (hsum : lookupRow (rows,1+leaves.length+2*start)=RationalRowMachine.canonicalRow total)
    (hinput : ∀ t∈terms,leafReference (t.2,leaves)< initial.length ∧
      lookupRow (initial,leafReference (t.2,leaves))=RationalRowMachine.canonicalRow (value t)) :
    lookupRow (run ((IndexedContextMapMachine.mapFrom entry leaves start terms).flatten.map prepareGate) rows,
      1+leaves.length+2*(start+terms.length))=
        RationalRowMachine.canonicalRow (fun j => total j+sumValues value terms j) := by
  induction terms generalizing rows start total with
  | nil =>
    simpa only [IndexedContextMapMachine.mapFrom,List.flatten_nil,List.map_nil,run,FoldMachine.fold_nil,
      List.length_nil,Nat.add_zero,sumValues,List.map_nil,List.sum_nil,Pi.zero_apply,add_zero] using hsum
  | cons t terms ih =>
    obtain ⟨tail,hr⟩:=hprefix
    have ht:=hinput t List.mem_cons_self
    have hm : lookupRow (rows,leafReference (t.2,leaves))=RationalRowMachine.canonicalRow (value t) := by
      rw [hr,lookup_append_left _ _ _ ht.1]
      exact ht.2
    have he:=entry_run leaves start t rows (value t) (value t) total hrows hm hsum
    let next := rows++[RationalRowMachine.canonicalRow (fun j => t.1.value*value t j),
      RationalRowMachine.canonicalRow (fun j => total j+t.1.value*value t j)]
    have hnlen : next.length=1+leaves.length+2*(start+1)+1 := by
      dsimp only [next]
      simp only [List.length_append,List.length_cons,List.length_nil]
      omega
    have hnsum : lookupRow (next,1+leaves.length+2*(start+1))=
        RationalRowMachine.canonicalRow (fun j => total j+t.1.value*value t j) := by
      have hidx : 1+leaves.length+2*(start+1)=rows.length+1 := by omega
      dsimp only [next]
      rw [hidx]
      unfold lookupRow
      rw [List.getElem?_append_right (by omega)]
      simp only [Nat.add_sub_cancel_left,List.getElem?_cons_succ,List.getElem?_cons_zero,Option.getD_some]
    have hnprefix : ∃ tail,next=initial++tail := by
      refine ⟨tail++[RationalRowMachine.canonicalRow (fun j => t.1.value*value t j),
        RationalRowMachine.canonicalRow (fun j => total j+t.1.value*value t j)],?_⟩
      simp only [next,hr,List.append_assoc]
    have hruns:=ih next (start+1) (fun j => total j+t.1.value*value t j) hnprefix hnlen hnsum
      (fun u hu => hinput u (List.mem_cons_of_mem t hu))
    rw [IndexedContextMapMachine.mapFrom,List.flatten_cons,List.map_append,run,FoldMachine.fold_append]
    change lookupRow (run ((IndexedContextMapMachine.mapFrom entry leaves (start+1) terms).flatten.map prepareGate)
      (run ((entry (t,(start,leaves))).map prepareGate) rows),_)=_
    rw [he]
    have hidx : 1+leaves.length+2*(start+(t::terms).length)=1+leaves.length+2*(start+1+terms.length) := by simp only [List.length_cons]; omega
    rw [hidx,hruns]
    apply congrArg RationalRowMachine.canonicalRow
    funext j
    simp only [sumValues,List.map_cons,List.sum_cons,Pi.add_apply]
    ring

end ImpDichotomy.Complexity.HomogeneousManifestAccumulator
