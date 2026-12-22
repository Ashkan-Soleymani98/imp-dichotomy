import ImpDichotomy.Algebra.EdgePrefixTransport
import ImpDichotomy.Algebra.EdgeTupleAssembly
import ImpDichotomy.Reconstruction.SemilatticeGenerators

/-! # The nested support induction for edge representations

This is the constructive tuple argument of Berman et al., Theorem 3.6.
All tuples below belong to the actual closed set `C`; the only externally
supplied witnesses are the specified small projections and prefix forks.
-/

namespace ImpDichotomy.Algebra

open Reconstruction
open scoped Classical

variable {D : Type} {k n : ℕ}

theorem edge_prefix_extension
    (hk : 2≤k) (t : (Fin (k+1) → D) → D) (ht : IsEdgeOperation t)
    (d : (Fin 2 → D) → D) (p : (Fin 3 → D) → D) (s : (Fin k → D) → D)
    (haux : EdgeAuxiliaryIdentities d p s) (R G C : Set (Fin n → D))
    (hRC : C⊆R) (hGC : G⊆C)
    (hRd : IsSubuniverse (coordinatewise d) R)
    (hCt : IsSubuniverse (coordinatewise t) C)
    (hCp : IsSubuniverse (coordinatewise p) C)
    (hCs : IsSubuniverse (coordinatewise s) C)
    (hproj : Semilattice.CoversProjections (k-1) R G)
    (hforks : CoversPrefixForks R G)
    (φ : Fin n → D) (hφ : φ∈R) (base : Fin n → D) (hbase : base∈C)
    (i : Fin n) (hbefore : ∀ x : Fin n,x.val < i.val → base x=φ x) :
    ∃ f∈C,(∀ x : Fin n,x.val < i.val → f x=φ x) ∧ f i=φ i := by
  let a := φ i
  let c := d ![φ i,base i]
  have hdfork : PrefixFork R i a c := by
    refine ⟨φ,hφ,coordinatewise d ![φ,base],hRd _ (by
      intro j
      fin_cases j
      · exact hφ
      · exact hRC hbase),?_,rfl,?_⟩
    · intro x hx
      change φ x=d (fun j => (![φ,base] j) x)
      have heq : (fun j => (![φ,base] j) x)=![φ x,φ x] := by
        funext j
        fin_cases j
        · rfl
        · exact hbefore x hx
      rw [heq,haux.d_idempotent]
    · change d (fun j => (![φ,base] j) i)=d ![φ i,base i]
      apply congrArg d
      funext j
      fin_cases j <;> rfl
  obtain ⟨u,hu,v,hv,huv,hui,hvi⟩ := hforks i a c hdfork
  have hforkC : PrefixFork C i a c := ⟨u,hGC hu,v,hGC hv,huv,hui,hvi⟩
  have hminority : d ![a,c]=c := haux.d_repeat (φ i) (base i)
  have hlocal : ∀ S : Finset (Fin n),(∀ x∈S,x.val < i.val) →
      ∃ f∈C,(∀ x∈S,f x=φ x) ∧ f i=a := by
    intro S
    refine Finset.strongInductionOn S ?_
    intro S ih hS
    by_cases hsmall : S.card≤k-2
    · obtain ⟨f,hf,hagree⟩ := hproj (insert i S) (by
        have hc := Finset.card_insert_le i S
        omega) φ hφ
      exact ⟨f,hGC hf,fun x hx => hagree x (Finset.mem_insert_of_mem hx),
        hagree i (Finset.mem_insert_self _ _)⟩
    · have hcard : k-1≤Fintype.card S := by
        simpa only [Fintype.card_coe] using (show k-1≤S.card by omega)
      let select : Fin (k-1) → S := fun j =>
        (Fintype.equivFin S).symm (Fin.castLE hcard j)
      have hinj : Function.Injective select := by
        intro j l heq
        have he := congrArg (Fintype.equivFin S) heq
        have he' : Fin.castLE hcard j=Fin.castLE hcard l := by
          simpa only [select,Equiv.apply_symm_apply] using he
        exact Fin.ext (congrArg (fun z : Fin (Fintype.card S) => z.val) he')
      have hrows : ∀ j : Fin (k-1),∃ f∈C,
          (∀ x∈S.erase (select j).val,f x=φ x) ∧ f i=a := by
        intro j
        exact ih _ (Finset.erase_ssubset (select j).property)
          (fun x hx => hS x (Finset.mem_of_mem_erase hx))
      choose rows hrowsC hrowsAgree hrowsI using hrows
      let zero : Fin (k-1) := ⟨0,by omega⟩
      have htail (x : Fin n) (hx : x∈S) :
          ∃ j : Fin (k-1),∀ l,l≠j → rows l x=φ x := by
        by_cases he : ∃ j : Fin (k-1),(select j).val=x
        · obtain ⟨j,hj⟩ := he
          refine ⟨j,?_⟩
          intro l hlj
          apply hrowsAgree l x (Finset.mem_erase.mpr ⟨?_,hx⟩)
          intro hl
          exact hlj (hinj (Subtype.ext (hl.symm.trans hj.symm)))
        · refine ⟨zero,?_⟩
          intro l _
          exact hrowsAgree l x (Finset.mem_erase.mpr
            ⟨fun hl => he ⟨l,hl.symm⟩,hx⟩)
      let middle := coordinatewise s (edgeSArguments hk base rows)
      have hmiddleC : middle∈C := by
        apply hCs
        intro j
        dsimp only [edgeSArguments]
        split_ifs
        · exact hbase
        · exact hrowsC _
      have hmiddleS : ∀ x∈S,middle x=φ x := by
        intro x hx
        obtain ⟨j,hj⟩ := htail x hx
        change s (fun l => edgeSArguments hk base rows l x)=φ x
        have heq : (fun l => edgeSArguments hk base rows l x)=
            edgeSArguments hk (φ x) (fun l => rows l x) := by
          funext l
          dsimp only [edgeSArguments]
          split_ifs
          · exact hbefore x (hS x hx)
          · rfl
        rw [heq]
        exact edge_s_one_exception hk haux (φ x) _ j hj
      have hmiddleI : middle i=c := by
        change s (fun l => edgeSArguments hk base rows l i)=c
        have heq : (fun l => edgeSArguments hk base rows l i)=
            edgeSArguments hk (base i) (fun _ => a) := by
          funext l
          dsimp only [edgeSArguments]
          split_ifs
          · rfl
          · exact hrowsI _
        rw [heq]
        exact edge_s_constant_tail hk haux a (base i)
      obtain ⟨g,hg,hgBefore,hgi⟩ := edge_minority_fork_transport d p s haux C hCp
        i a c hminority hforkC (rows zero) (hrowsC zero) (hrowsI zero)
      let final := coordinatewise t (edgeTArguments hk g middle rows)
      have hfinalC : final∈C := by
        apply hCt
        intro j
        dsimp only [edgeTArguments]
        split_ifs
        · exact hg
        · exact hmiddleC
        · exact hrowsC _
      refine ⟨final,hfinalC,?_,?_⟩
      · intro x hx
        obtain ⟨j,hj⟩ := htail x hx
        change t (fun l => edgeTArguments hk g middle rows l x)=φ x
        have heq : (fun l => edgeTArguments hk g middle rows l x)=
            edgeTArguments hk (rows zero x) (φ x) (fun l => rows l x) := by
          funext l
          dsimp only [edgeTArguments]
          split_ifs
          · exact hgBefore x (hS x hx)
          · exact hmiddleS x hx
          · rfl
        rw [heq]
        exact edge_t_one_exception hk ht (φ x) _ j hj
      · change t (fun l => edgeTArguments hk g middle rows l i)=a
        have heq : (fun l => edgeTArguments hk g middle rows l i)=
            edgeTArguments hk c c (fun _ => a) := by
          funext l
          dsimp only [edgeTArguments]
          split_ifs
          · exact hgi
          · exact hmiddleI
          · exact hrowsI _
        rw [heq]
        exact edge_t_constant_tail hk ht a c
  obtain ⟨f,hf,hagree,hfi⟩ := hlocal (Finset.univ.filter (fun x => x.val < i.val))
    (by intro x hx; exact (Finset.mem_filter.mp hx).2)
  exact ⟨f,hf,fun x hx => hagree x (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hx⟩),hfi⟩

end ImpDichotomy.Algebra
