import ImpDichotomy.Complexity.LinearEquationSourceTemplates
import ImpDichotomy.CSP.HeterogeneousGlobalValues

/-! # Global semantics of the actual indexed quotient-equation writer -/

namespace ImpDichotomy.Complexity.LinearEquationDictionary

open Algorithm Algebra CSP LinearKernelWitnessCatalogue IndexedPrimeEquationMachine

variable {D : Type} [Fintype D] [DecidableEq D] {m n R : ℕ}

def variableSubset (w : (Fin m → D) → D) (P : CSP.ScopedInstance (Fin n) D)
    (hclosed : ∀ x, IsSubuniverse w (P.domains x : Set D)) (hne : P.NonemptyDomains)
    (x : P.vars) : GoodSubset w := ⟨P.domains x.val,hclosed x.val,hne x.val x.property⟩

noncomputable def variableWitness (w : (Fin m → D) → D) (hm : 2 ≤ m)
    (P : CSP.ScopedInstance (Fin n) D) (hclosed : ∀ x, IsSubuniverse w (P.domains x : Set D))
    (hne : P.NonemptyDomains) (x : P.vars) := witness w hm (variableSubset w P hclosed hne x)

def CoordinatesAgree (w : (Fin m → D) → D) (hm : 2 ≤ m) (P : CSP.ScopedInstance (Fin n) D)
    (hclosed : ∀ x, IsSubuniverse w (P.domains x : Set D)) (hne : P.NonemptyDomains)
    (φ : P.vars → Finset D) (hφ : ∀ x, φ x ∈ LinearKernelCodeMachine.quotientDomain w (P.domains x.val))
    (values : ∀ p : ℕ, ℕ → ZMod p) : Prop :=
  ∀ (x : P.vars) (S : GoodSubset w) (hS : S.val=P.domains x.val) j,
    values ((witness w hm S).prime j)
    (x.val.val * blockWidth w hm+j.val)=
      (witness w hm S).equiv ⟨φ x,by rw [hS];exact hφ x⟩ j

theorem feasible_represents (P : CSP.ScopedInstance (Fin n) D) (raw : ScopedInstanceMachine.Data (D := D))
    (hraw : ScopedInstanceMachine.Represents P raw) :
    LinearEquationTemplateMachine.feasible raw=true ↔ P.NonemptyDomains := by
  rw [LinearEquationTemplateMachine.feasible,hraw.1,hraw.2.1,List.all_eq_true]
  constructor
  · intro h x hx
    have hm := h x.val (List.mem_map.mpr ⟨⟨x,hx⟩,finiteScopeEnumeration_complete _ _,rfl⟩)
    simpa only [LinearEquationTemplateMachine.nonemptyAt,DomainTableMachine.lookup_ofFn,decide_eq_true_eq,
      ←Finset.nonempty_iff_ne_empty] using hm
  · intro h x hx
    obtain ⟨y,_,rfl⟩ := List.mem_map.mp hx
    simpa only [LinearEquationTemplateMachine.nonemptyAt,DomainTableMachine.lookup_ofFn,decide_eq_true_eq,
      ←Finset.nonempty_iff_ne_empty] using h y.val y.property

theorem constraint_equations_iff (w : (Fin m → D) → D) (hm : 2 ≤ m)
    (P : CSP.ScopedInstance (Fin n) D) (hclosed : ∀ x, IsSubuniverse w (P.domains x : Set D))
    (hne : P.NonemptyDomains) (c : CSP.ScopedConstraint (Fin n) D) (hcP : c∈P.constraints)
    (hc : c.scope.card ≤ R)
    (htable : ∀ a : Fin m → c.scope → D, (∀ i,a i∈c.table) → (fun x => w (fun i => a i x))∈c.table)
    (raw : ScopedTableMachine.ConstraintData (D := D)) (hraw : ScopedTableMachine.Represents c raw)
    (φ : P.vars → Finset D) (hφ : ∀ x, φ x ∈ LinearKernelCodeMachine.quotientDomain w (P.domains x.val))
    (values : ∀ p : ℕ, ℕ → ZMod p) (hcoords : CoordinatesAgree w hm P hclosed hne φ hφ values) :
    (fun x : c.scope => φ ⟨x.val,P.scopes_subset c hcP x.property⟩)∈
      (LinearQuotientMachine.quotientConstraint w P.domains c).table ↔
      ∀ e ∈ constraint (blockWidth w hm)
        (LinearEquationTemplateMachine.prepareConstraint w (dictionary (R := R) w hm) (raw,List.ofFn P.domains)),
          e.Holds values := by
  let hlocal : ∀ x∈c.scope,(P.domains x).Nonempty := fun x hx => hne x (P.scopes_subset c hcP hx)
  let T := sourceTemplate w P.domains c hc hclosed hlocal
  let row : ∀ i, LinearKernelCodeMachine.quotientDomain w (localSubsets w P.domains c hclosed hlocal i).val :=
    fun i => ⟨φ ⟨((finiteScopeIndex c.scope).symm i).val,
      P.scopes_subset c hcP ((finiteScopeIndex c.scope).symm i).property⟩,hφ _⟩
  let scope : Fin c.scope.card → ℕ := fun i => ((finiteScopeIndex c.scope).symm i).val.val
  have hagree : Agrees (fun i => witness w hm (T.2.1 i)) (blockWidth w hm) scope row values := by
    intro i j
    exact hcoords ⟨((finiteScopeIndex c.scope).symm i).val,
      P.scopes_subset c hcP ((finiteScopeIndex c.scope).symm i).property⟩ (T.2.1 i) rfl j
  have h := table_iff_equations w hm T (sourceTemplate_closed w P.domains c hc hclosed hlocal htable)
    scope row values hagree
  have hrow : unliftRow w P.domains c hclosed hlocal row=
      (fun x : c.scope => φ ⟨x.val,P.scopes_subset c hcP x.property⟩) := by
    funext x
    simp only [unliftRow,row,Equiv.symm_apply_apply]
  have hscope : List.ofFn scope=ScopedTableMachine.scopeData c.scope :=
    RelationPaletteMachine.tupleData_eq_ofFn c.scope (fun x => x.val.val)
  rw [show row∈T.2.2 ↔ unliftRow w P.domains c hclosed hlocal row∈
    (LinearQuotientMachine.quotientConstraint w P.domains c).table from mem_localTable _ _ _ _ _ _,hrow,hscope] at h
  simpa only [LinearEquationTemplateMachine.prepareConstraint,templates_represents w P.domains c hc hclosed hlocal raw hraw,hraw.1,T] using h

private theorem forall₂_right_member {A B : Type} {rel : A → B → Prop} {as : List A} {bs : List B}
    (h : List.Forall₂ rel as bs) {b : B} (hb : b∈bs) : ∃ a∈as,rel a b := by
  induction h with
  | nil => simp at hb
  | @cons a b as bs hab h ih =>
    rcases List.mem_cons.mp hb with rfl|hb
    · exact ⟨a,by simp,hab⟩
    · obtain ⟨a',ha',hr⟩:=ih hb
      exact ⟨a',by simp [ha'],hr⟩

private theorem forall₂_left_member {A B : Type} {rel : A → B → Prop} {as : List A} {bs : List B}
    (h : List.Forall₂ rel as bs) {a : A} (ha : a∈as) : ∃ b∈bs,rel a b := by
  induction h with
  | nil => simp at ha
  | @cons a b as bs hab h ih =>
    rcases List.mem_cons.mp ha with rfl|ha
    · exact ⟨b,by simp,hab⟩
    · obtain ⟨b',hb',hr⟩:=ih ha
      exact ⟨b',by simp [hb'],hr⟩

theorem all_equations_iff (w : (Fin m → D) → D) (hm : 2 ≤ m)
    (P : CSP.ScopedInstance (Fin n) D) (hclosed : ∀ x, IsSubuniverse w (P.domains x : Set D))
    (hne : P.NonemptyDomains) (hbound : P.BoundedArity R)
    (htables : ∀ c∈P.constraints,∀ a : Fin m → c.scope → D,
      (∀ i,a i∈c.table) → (fun x => w (fun i => a i x))∈c.table)
    (raw : ScopedInstanceMachine.Data (D := D)) (hraw : ScopedInstanceMachine.Represents P raw)
    (φ : P.vars → Finset D) (hφ : ∀ x, φ x ∈ LinearKernelCodeMachine.quotientDomain w (P.domains x.val))
    (values : ∀ p : ℕ, ℕ → ZMod p) (hcoords : CoordinatesAgree w hm P hclosed hne φ hφ values) :
    φ∈(LinearQuotientMachine.quotientInstance w P).Solutions ↔
      ∀ e∈(LinearEquationTemplateMachine.write w (dictionary (R := R) w hm) (blockWidth w hm) raw).2.2,
        e.Holds values := by
  change ((∀ x,φ x ∈ LinearKernelCodeMachine.quotientDomain w (P.domains x.val)) ∧ ∀ c hc,_) ↔ _
  rw [and_iff_right hφ]
  constructor
  · intro h e he
    simp only [LinearEquationTemplateMachine.write,IndexedPrimeEquationMachine.write,
      LinearEquationTemplateMachine.prepare,List.flatMap_map,Function.comp_def] at he
    obtain ⟨rc,hrc,he⟩ := List.mem_flatMap.mp he
    obtain ⟨c,hc,hrep⟩ := forall₂_right_member hraw.2.2 hrc
    rw [hraw.2.1] at he
    apply ((constraint_equations_iff w hm P hclosed hne c hc (hbound c hc) (htables c hc) rc hrep φ hφ values hcoords).mp ?_) e he
    exact h _ (List.mem_map.mpr ⟨c,hc,rfl⟩)
  · intro h c hc
    obtain ⟨source,hs,rfl⟩ := List.mem_map.mp hc
    obtain ⟨rc,hrc,hrep⟩ := forall₂_left_member hraw.2.2 hs
    apply (constraint_equations_iff w hm P hclosed hne source hs (hbound source hs) (htables source hs) rc hrep φ hφ values hcoords).mpr
    intro e he
    apply h e
    simp only [LinearEquationTemplateMachine.write,IndexedPrimeEquationMachine.write,
      LinearEquationTemplateMachine.prepare,List.flatMap_map,Function.comp_def]
    rw [hraw.2.1]
    exact List.mem_flatMap.mpr ⟨rc,hrc,he⟩

end ImpDichotomy.Complexity.LinearEquationDictionary
