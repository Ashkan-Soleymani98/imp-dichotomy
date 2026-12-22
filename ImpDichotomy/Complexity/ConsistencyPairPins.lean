import ImpDichotomy.Complexity.ConsistencyTupleCorrectness
import ImpDichotomy.Complexity.ArcSupportCorrectness
import ImpDichotomy.CSP.CycleConsistency

/-! # Two requested values with repeated-scope consistency -/

namespace ImpDichotomy.Complexity.ConsistencyPins

variable {X D : Type} {r : ℕ}

theorem append_pair_iff (pins : List (X × D)) (x y : X) (a b : D) (hxy : x=y → a=b) :
    Reduction.PinListConsistent (pins++[(x,a),(y,b)]) ↔
      Reduction.PinListConsistent pins ∧ (∀c,(x,c)∈pins → c=a) ∧ (∀c,(y,c)∈pins → c=b) := by
  rw [show pins++[(x,a),(y,b)]=(pins++[(x,a)])++[(y,b)] by simp only [List.append_assoc,List.singleton_append],
    append_singleton_iff,append_singleton_iff]
  constructor
  · rintro ⟨⟨hc,hx⟩,hy⟩
    exact ⟨hc,hx,fun c hc => hy c (List.mem_append_left _ hc)⟩
  · rintro ⟨hc,hx,hy⟩
    refine ⟨⟨hc,hx⟩,?_⟩
    intro c hc
    rcases List.mem_append.mp hc with hbase|hpin
    · exact hy c hbase
    · have he := List.mem_singleton.mp hpin
      have hvar : x=y := (congrArg Prod.fst he).symm
      exact (congrArg Prod.snd he).trans (hxy hvar)

theorem ofFn_append_pair_iff (scope : Fin r → X) (values : Fin r → D)
    (x y : X) (a b : D) (hxy : x=y → a=b) :
    Reduction.PinListConsistent (List.ofFn (fun i => (scope i,values i))++[(x,a),(y,b)]) ↔
      (∀i j,scope i=scope j → values i=values j) ∧
      (∀i,scope i=x → values i=a) ∧ (∀i,scope i=y → values i=b) := by
  rw [append_pair_iff _ x y a b hxy,ofFn_iff]
  apply and_congr_right
  intro _
  apply and_congr
  · constructor
    · intro h i hi
      exact h (values i) (List.mem_ofFn.mpr ⟨i,Prod.ext hi rfl⟩)
    · intro h c hc
      obtain ⟨i,hi⟩:=List.mem_ofFn.mp hc
      exact (congrArg Prod.snd hi).symm.trans (h i (congrArg Prod.fst hi))
  · constructor
    · intro h i hi
      exact h (values i) (List.mem_ofFn.mpr ⟨i,Prod.ext hi rfl⟩)
    · intro h c hc
      obtain ⟨i,hi⟩:=List.mem_ofFn.mp hc
      exact (congrArg Prod.snd hi).symm.trans (h i (congrArg Prod.fst hi))

end ImpDichotomy.Complexity.ConsistencyPins

namespace ImpDichotomy.Complexity.ConsistencyTupleMachine

variable {D : Type} [Fintype D] [DecidableEq D] {Γ : Language D} {n : ℕ}

theorem check_pairSupported (c : Constraint Γ (Fin n)) (domains : CSP.Domains (Fin n) D)
    (tuple : Fin (Γ.arity c.symbol) → D) (x y : Fin n) (a b : D) (hxy : x=y → a=b) :
    check (List.ofFn tuple,(List.ofFn (fun i => (c.scope i).val),(List.ofFn domains,[(x.val,a),(y.val,b)])))=true ↔
      CSP.TupleAdmissible c domains tuple ∧
        (∀i,c.scope i=x → tuple i=a) ∧ (∀i,c.scope i=y → tuple i=b) := by
  rw [check,Bool.and_eq_true,Bool.and_eq_true]
  simp only [List.length_ofFn,decide_true,true_and,domainsCheck_ofFn,pins,scopePins_ofFn,
    PinConsistencyMachine.check_eq_true_iff,ConsistencyPins.ofFn_append_pair_iff _ _ _ _ _ _
      (fun he => hxy (Fin.ext he))]
  constructor
  · rintro ⟨hdom,hrep,hx,hy⟩
    exact ⟨⟨hdom,fun i j hij => hrep i j (congrArg Fin.val hij)⟩,
      (fun i hi => hx i (congrArg Fin.val hi)),fun i hi => hy i (congrArg Fin.val hi)⟩
  · rintro ⟨⟨hdom,hrep⟩,hx,hy⟩
    exact ⟨hdom,(fun i j hij => hrep i j (Fin.ext hij)),
      (fun i hi => hx i (Fin.ext hi)),fun i hi => hy i (Fin.ext hi)⟩

end ImpDichotomy.Complexity.ConsistencyTupleMachine

namespace ImpDichotomy.Complexity.ArcSupportMachine

variable {D : Type} [Fintype D] [DecidableEq D] {Γ : Language D} {n : ℕ}

theorem pairSupported_canonical (c : Constraint Γ (Fin n)) (domains : CSP.Domains (Fin n) D)
    (x y : Fin n) (a b : D) (hxy : x=y → a=b) :
    existsTuple Γ (BinaryInput.Unbounded.eraseConstraint c,(List.ofFn domains,[(x.val,a),(y.val,b)]))=true ↔
      ∃tuple∈Γ.table c.symbol,CSP.TupleAdmissible c domains tuple ∧
        (∀i,c.scope i=x → tuple i=a) ∧ (∀i,c.scope i=y → tuple i=b) := by
  simp only [existsTuple,BinaryInput.Unbounded.eraseConstraint,tuples_name,table,List.any_map,
    Function.comp_def,List.any_eq_true,Finset.mem_toList,ConsistencyTupleMachine.check_pairSupported _ _ _ _ _ _ _ hxy]

end ImpDichotomy.Complexity.ArcSupportMachine
