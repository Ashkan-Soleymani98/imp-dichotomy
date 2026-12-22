import ImpDichotomy.Complexity.LinearEquationDictionary
import ImpDichotomy.Complexity.LinearQuotientAlgebra
import ImpDichotomy.CSP.TreeDuality

/-! # Exact dictionary keys of represented current quotient constraints -/

namespace ImpDichotomy.Complexity.LinearEquationDictionary

open Algorithm Algebra CSP LinearKernelWitnessCatalogue

variable {D : Type} [Fintype D] [DecidableEq D] {m n R : ℕ}

def domainConstraint (domains : CSP.Domains (Fin n) D) (c : CSP.ScopedConstraint (Fin n) D) :
    CSP.ScopedConstraint (Fin n) (Finset D) where
  scope := c.scope
  table := {fun x => domains x.val}

theorem localDomains_represents (domains : CSP.Domains (Fin n) D)
    (c : CSP.ScopedConstraint (Fin n) D) (raw : ScopedTableMachine.ConstraintData (D := D))
    (hraw : ScopedTableMachine.Represents c raw) :
    LinearEquationTemplateMachine.localDomains (raw,List.ofFn domains)=
      ScopedTableMachine.tupleData c.scope (fun x => domains x.val) := by
  rw [LinearEquationTemplateMachine.localDomains,hraw.1]
  simp only [ScopedTableMachine.scopeData,ScopedTableMachine.tupleData,List.map_map,Function.comp_def]
  apply congrArg (fun f => (finiteScopeEnumeration c.scope).map f)
  funext x
  exact DomainTableMachine.lookup_ofFn domains x.val

theorem domainTable_represents (domains : CSP.Domains (Fin n) D)
    (c : CSP.ScopedConstraint (Fin n) D) (raw : ScopedTableMachine.ConstraintData (D := D))
    (hraw : ScopedTableMachine.Represents c raw) :
    ScopedTableMachine.Represents (domainConstraint domains c)
      (LinearEquationTemplateMachine.domainTable (raw,List.ofFn domains)) := by
  refine ⟨hraw.1,?_⟩
  intro values
  simp only [LinearEquationTemplateMachine.domainTable,localDomains_represents domains c raw hraw,
    List.mem_singleton,domainConstraint,Finset.mem_singleton]
  constructor
  · intro h
    exact ⟨_,rfl,h.symm⟩
  · rintro ⟨a,rfl,h⟩
    exact h.symm

noncomputable def localSubsets (w : (Fin m → D) → D) (domains : CSP.Domains (Fin n) D)
    (c : CSP.ScopedConstraint (Fin n) D) (hclosed : ∀ x, IsSubuniverse w (domains x : Set D))
    (hne : ∀ x ∈ c.scope, (domains x).Nonempty) : Fin c.scope.card → GoodSubset w :=
  fun i => ⟨domains ((finiteScopeIndex c.scope).symm i).val,
    hclosed _,hne _ ((finiteScopeIndex c.scope).symm i).property⟩

def unliftRow (w : (Fin m → D) → D) (domains : CSP.Domains (Fin n) D)
    (c : CSP.ScopedConstraint (Fin n) D) (hclosed : ∀ x, IsSubuniverse w (domains x : Set D))
    (hne : ∀ x ∈ c.scope, (domains x).Nonempty)
    (a : ∀ i, LinearKernelCodeMachine.quotientDomain w (localSubsets w domains c hclosed hne i).val) :
    c.scope → Finset D := fun x => (a (finiteScopeIndex c.scope x)).val

noncomputable def localTable (w : (Fin m → D) → D) (domains : CSP.Domains (Fin n) D)
    (c : CSP.ScopedConstraint (Fin n) D) (hclosed : ∀ x, IsSubuniverse w (domains x : Set D))
    (hne : ∀ x ∈ c.scope, (domains x).Nonempty) :
    Finset (∀ i, LinearKernelCodeMachine.quotientDomain w (localSubsets w domains c hclosed hne i).val) := by
  classical
  exact Finset.univ.filter (fun a => unliftRow w domains c hclosed hne a ∈
    (LinearQuotientMachine.quotientConstraint w domains c).table)

@[simp]
theorem mem_localTable (w : (Fin m → D) → D) (domains : CSP.Domains (Fin n) D)
    (c : CSP.ScopedConstraint (Fin n) D) (hclosed : ∀ x, IsSubuniverse w (domains x : Set D))
    (hne : ∀ x ∈ c.scope, (domains x).Nonempty) (a) :
    a ∈ localTable w domains c hclosed hne ↔
      unliftRow w domains c hclosed hne a ∈ (LinearQuotientMachine.quotientConstraint w domains c).table := by
  classical
  simp only [localTable,Finset.mem_filter,Finset.mem_univ,true_and]

theorem quotientTuple_mem_domain (w : (Fin m → D) → D) (domains : CSP.Domains (Fin n) D)
    (c : CSP.ScopedConstraint (Fin n) D) (hclosed : ∀ x, IsSubuniverse w (domains x : Set D))
    {b : c.scope → Finset D} (hb : b ∈ (LinearQuotientMachine.quotientConstraint w domains c).table)
    (x : c.scope) : b x ∈ LinearKernelCodeMachine.quotientDomain w (domains x.val) := by
  obtain ⟨a,_,hadm,he⟩ := (LinearQuotientMachine.quotientConstraint_mem_iff w domains c b).mp hb
  rw [←he x]
  exact LinearKernelCodeMachine.block_mem w (domains x.val) (hclosed x.val) ⟨a x,hadm x⟩

noncomputable def liftRow (w : (Fin m → D) → D) (domains : CSP.Domains (Fin n) D)
    (c : CSP.ScopedConstraint (Fin n) D) (hclosed : ∀ x, IsSubuniverse w (domains x : Set D))
    (hne : ∀ x ∈ c.scope, (domains x).Nonempty)
    {b : c.scope → Finset D} (hb : b ∈ (LinearQuotientMachine.quotientConstraint w domains c).table) :
    ∀ i, LinearKernelCodeMachine.quotientDomain w (localSubsets w domains c hclosed hne i).val :=
  fun i => ⟨b ((finiteScopeIndex c.scope).symm i),quotientTuple_mem_domain w domains c hclosed hb _⟩

@[simp]
theorem unliftRow_liftRow (w : (Fin m → D) → D) (domains : CSP.Domains (Fin n) D)
    (c : CSP.ScopedConstraint (Fin n) D) (hclosed : ∀ x, IsSubuniverse w (domains x : Set D))
    (hne : ∀ x ∈ c.scope, (domains x).Nonempty)
    {b : c.scope → Finset D} (hb : b ∈ (LinearQuotientMachine.quotientConstraint w domains c).table) :
    unliftRow w domains c hclosed hne (liftRow w domains c hclosed hne hb)=b := by
  funext x
  simp only [unliftRow,liftRow,Equiv.symm_apply_apply]

noncomputable def sourceTemplate (w : (Fin m → D) → D) (domains : CSP.Domains (Fin n) D)
    (c : CSP.ScopedConstraint (Fin n) D) (hc : c.scope.card ≤ R)
    (hclosed : ∀ x, IsSubuniverse w (domains x : Set D)) (hne : ∀ x ∈ c.scope, (domains x).Nonempty) :
    GoodTemplate w R :=
  ⟨⟨c.scope.card,by omega⟩,localSubsets w domains c hclosed hne,localTable w domains c hclosed hne⟩

theorem code_sourceTemplate (w : (Fin m → D) → D) (domains : CSP.Domains (Fin n) D)
    (c : CSP.ScopedConstraint (Fin n) D) (hc : c.scope.card ≤ R)
    (hclosed : ∀ x, IsSubuniverse w (domains x : Set D)) (hne : ∀ x ∈ c.scope, (domains x).Nonempty) :
    code w (sourceTemplate w domains c hc hclosed hne)=
      (RelationPaletteMachine.template (domainConstraint domains c) hc,
        RelationPaletteMachine.template (LinearQuotientMachine.quotientConstraint w domains c) hc) := by
  classical
  apply Prod.ext
  · simp only [code,sourceTemplate,RelationPaletteMachine.template,domainConstraint,Finset.image_singleton]
    rfl
  · apply congrArg (Sigma.mk (⟨c.scope.card,by omega⟩ : Fin (R+1)))
    apply Finset.ext
    intro values
    change values ∈ (localTable w domains c hclosed hne).image (fun a i => (a i).val) ↔
      values ∈ (LinearQuotientMachine.quotientConstraint w domains c).table.image
        (fun b i => b ((finiteScopeIndex c.scope).symm i))
    constructor
    · intro h
      obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp h
      exact Finset.mem_image.mpr ⟨unliftRow w domains c hclosed hne a,(mem_localTable _ _ _ _ _ _).mp ha,
        funext (fun i => congrArg (fun j => (a j).val) ((finiteScopeIndex c.scope).apply_symm_apply i))⟩
    · intro h
      obtain ⟨b,hb,rfl⟩ := Finset.mem_image.mp h
      exact Finset.mem_image.mpr ⟨liftRow w domains c hclosed hne hb,
        (mem_localTable _ _ _ _ _ _).mpr (by rw [unliftRow_liftRow];exact hb),rfl⟩

theorem templates_represents (w : (Fin m → D) → D) (domains : CSP.Domains (Fin n) D)
    (c : CSP.ScopedConstraint (Fin n) D) (hc : c.scope.card ≤ R)
    (hclosed : ∀ x, IsSubuniverse w (domains x : Set D)) (hne : ∀ x ∈ c.scope, (domains x).Nonempty)
    (raw : ScopedTableMachine.ConstraintData (D := D)) (hraw : ScopedTableMachine.Represents c raw) :
    LinearEquationTemplateMachine.templates w (raw,List.ofFn domains)=
      code w (sourceTemplate w domains c hc hclosed hne) := by
  rw [code_sourceTemplate]
  exact Prod.ext
    (RelationPaletteMachine.classify_represents (domainConstraint domains c) hc _ (domainTable_represents domains c raw hraw))
    (RelationPaletteMachine.classify_represents (LinearQuotientMachine.quotientConstraint w domains c) hc _
      (LinearQuotientMachine.constraint_represents w domains c raw hraw))

theorem sourceTemplate_closed (w : (Fin m → D) → D) (domains : CSP.Domains (Fin n) D)
    (c : CSP.ScopedConstraint (Fin n) D) (hc : c.scope.card ≤ R)
    (hclosed : ∀ x, IsSubuniverse w (domains x : Set D)) (hne : ∀ x ∈ c.scope, (domains x).Nonempty)
    (htable : ∀ a : Fin m → c.scope → D, (∀ i, a i ∈ c.table) → (fun x => w (fun i => a i x)) ∈ c.table) :
    IsSubuniverse (fun (args : Fin m → ∀ i, LinearKernelCodeMachine.quotientDomain w
      (localSubsets w domains c hclosed hne i).val) i =>
      operation w (localSubsets w domains c hclosed hne i) (fun q => args q i))
      (localTable w domains c hclosed hne : Set _) := by
  intro a ha
  apply (mem_localTable _ _ _ _ _ _).mpr
  have h := LinearQuotientMachine.quotientConstraint_closed w domains hclosed c htable
    (fun i => unliftRow w domains c hclosed hne (a i))
    (fun i => (mem_localTable _ _ _ _ _ _).mp (ha i))
  convert h using 1
  funext x
  simp only [unliftRow,operation,localSubsets,Equiv.symm_apply_apply]

end ImpDichotomy.Complexity.LinearEquationDictionary
