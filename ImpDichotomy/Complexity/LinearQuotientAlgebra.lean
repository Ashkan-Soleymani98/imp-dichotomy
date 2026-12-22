import ImpDichotomy.Complexity.LinearQuotientCorrectness

/-! # Heterogeneous operation preservation of the exact quotient image tables

Each variable uses the quotient operation of its own current domain. The
only solution transport asserted here is the forward image of an original
solution. Individual quotient table tuples have original witnesses; a
simultaneous lifting of an arbitrary quotient solution is not assumed.
-/

namespace ImpDichotomy.Complexity.LinearQuotientMachine

open Algorithm Algebra

variable {D : Type} [Fintype D] [DecidableEq D] {m n : ℕ}

theorem quotientConstraint_mem_iff (w : (Fin m → D) → D) (domains : CSP.Domains (Fin n) D)
    (c : CSP.ScopedConstraint (Fin n) D) (b : c.scope → Finset D) :
    b∈(quotientConstraint w domains c).table ↔ ∃a∈c.table,c.Admissible domains a ∧
      ∀x,LinearKernelCodeMachine.block w (domains x.val) (a x)=b x := by
  change b∈(c.admissibleTable domains).image _ ↔ _
  rw [Finset.mem_image]
  constructor
  · rintro ⟨a,ha,he⟩
    obtain ⟨hatable,hadm⟩:=(c.mem_admissibleTable domains a).mp ha
    exact ⟨a,hatable,hadm,fun x => congrFun he x⟩
  · rintro ⟨a,ha,hadm,he⟩
    exact ⟨a,(c.mem_admissibleTable domains a).mpr ⟨ha,hadm⟩,funext he⟩

theorem quotientConstraint_closed (w : (Fin m → D) → D) (domains : CSP.Domains (Fin n) D)
    (hdomains : ∀x,IsSubuniverse w (domains x : Set D)) (c : CSP.ScopedConstraint (Fin n) D)
    (htable : ∀a : Fin m → c.scope → D,(∀i,a i∈c.table) → (fun x => w (fun i => a i x))∈c.table)
    (a : Fin m → c.scope → Finset D) (ha : ∀i,a i∈(quotientConstraint w domains c).table) :
    (fun x => LinearKernelCodeMachine.operation w (domains x.val) (fun i => a i x))∈(quotientConstraint w domains c).table := by
  classical
  have hex (i : Fin m) : ∃u∈c.table,c.Admissible domains u ∧
      ∀x,LinearKernelCodeMachine.block w (domains x.val) (u x)=a i x :=
    (quotientConstraint_mem_iff w domains c (a i)).mp (ha i)
  choose u hu hadm hcode using hex
  apply (quotientConstraint_mem_iff w domains c _).mpr
  refine ⟨fun x => w (fun i => u i x),htable u hu,?_,?_⟩
  · intro x
    exact hdomains x.val _ (fun i => hadm i x)
  · intro x
    have h := LinearKernelCodeMachine.operation_block w (domains x.val) (hdomains x.val)
      (fun i => (⟨u i x,hadm i x⟩ : ↥(domains x.val : Set D)))
    have heq : (fun i => LinearKernelCodeMachine.block w (domains x.val) (u i x))=(fun i => a i x) :=
      funext (fun i => hcode i x)
    rw [heq] at h
    exact h.symm

theorem quotient_domains_closed (w : (Fin m → D) → D) (P : CSP.ScopedInstance (Fin n) D)
    (hclosed : ∀x,IsSubuniverse w (P.domains x : Set D)) (x : Fin n)
    (a : Fin m → Finset D) (ha : ∀i,a i∈(quotientInstance w P).domains x) :
    LinearKernelCodeMachine.operation w (P.domains x) a∈(quotientInstance w P).domains x :=
  LinearKernelCodeMachine.operation_mem w (P.domains x) (hclosed x) a ha

theorem quotient_tables_closed (w : (Fin m → D) → D) (P : CSP.ScopedInstance (Fin n) D)
    (hclosed : ∀x,IsSubuniverse w (P.domains x : Set D))
    (htables : ∀c∈P.constraints,∀a : Fin m → c.scope → D,
      (∀i,a i∈c.table) → (fun x => w (fun i => a i x))∈c.table) :
    ∀c∈(quotientInstance w P).constraints,∀a : Fin m → c.scope → Finset D,
      (∀i,a i∈c.table) →
        (fun x => LinearKernelCodeMachine.operation w (P.domains x.val) (fun i => a i x))∈c.table := by
  intro c hc
  obtain ⟨source,hs,rfl⟩:=List.mem_map.mp hc
  exact quotientConstraint_closed w P.domains hclosed source (htables source hs)

noncomputable def quotientAssignment (w : (Fin m → D) → D) (P : CSP.ScopedInstance (Fin n) D)
    (φ : P.vars → D) : (quotientInstance w P).vars → Finset D :=
  fun x => LinearKernelCodeMachine.block w (P.domains x.val) (φ x)

theorem quotient_solution_map (w : (Fin m → D) → D) (P : CSP.ScopedInstance (Fin n) D)
    (hclosed : ∀x,IsSubuniverse w (P.domains x : Set D)) (φ : P.vars → D) (hφ : φ∈P.Solutions) :
    quotientAssignment w P φ∈(quotientInstance w P).Solutions := by
  refine ⟨?_,?_⟩
  · intro x
    exact LinearKernelCodeMachine.block_mem w (P.domains x.val) (hclosed x.val) ⟨φ x,hφ.1 x⟩
  · intro c hc
    obtain ⟨source,hs,rfl⟩:=List.mem_map.mp hc
    apply (quotientConstraint_mem_iff w P.domains source _).mpr
    refine ⟨fun x => φ ⟨x.val,P.scopes_subset source hs x.property⟩,hφ.2 source hs,?_,?_⟩
    · intro x
      exact hφ.1 _
    · intro x
      rfl

end ImpDichotomy.Complexity.LinearQuotientMachine
