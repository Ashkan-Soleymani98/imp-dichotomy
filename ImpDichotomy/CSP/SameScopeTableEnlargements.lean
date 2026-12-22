import ImpDichotomy.CSP.Irreducibility

/-!
# Same-scope table enlargement preserves the irreducibility alternatives

Scopes and both directions of clause incidence are retained explicitly.
The relation is stated on actual finite tables, not merely on assignment
predicates. Nullary clauses are retained in the clause lists.
-/

namespace ImpDichotomy.CSP

variable {X D : Type} [DecidableEq X] [DecidableEq D]

namespace ScopedConstraint

def TableEnlargement (c d : ScopedConstraint X D) : Prop :=
  ∃ (S : Finset X) (C T : Finset (S→D)),c=⟨S,C⟩ ∧ d=⟨S,T⟩ ∧ C⊆T

omit [DecidableEq X] [DecidableEq D] in
theorem TableEnlargement.refl (c : ScopedConstraint X D) : c.TableEnlargement c :=
  ⟨c.scope,c.table,c.table,rfl,rfl,Finset.Subset.refl _⟩

omit [DecidableEq X] [DecidableEq D] in
theorem TableEnlargement.scope_eq {c d : ScopedConstraint X D} (h : c.TableEnlargement d) :
    c.scope=d.scope := by
  obtain ⟨S,C,T,rfl,rfl,_⟩ := h
  rfl

omit [DecidableEq X] [DecidableEq D] in
theorem TableEnlargement.of_scope_eq {c d : ScopedConstraint X D} (h : c.scope=d.scope)
    (hrows : ∀ a∈c.table,∃ b∈d.table,∀ x : c.scope,
      a x=b ⟨x.val,h ▸ x.property⟩) : c.TableEnlargement d := by
  rcases c with ⟨S,C⟩
  rcases d with ⟨T,E⟩
  change S=T at h
  subst T
  refine ⟨S,C,E,rfl,rfl,?_⟩
  intro a ha
  obtain ⟨b,hb,heq⟩ := hrows a ha
  have hab : a=b := by
    funext x
    simpa only [Subtype.eta] using heq x
  exact hab.symm ▸ hb

theorem TableEnlargement.project {c d : ScopedConstraint X D} (h : c.TableEnlargement d)
    (domains : Domains X D) (A : Finset X) :
    (c.project domains A).TableEnlargement (d.project domains A) := by
  obtain ⟨S,C,T,rfl,rfl,hsub⟩ := h
  refine ⟨S∩A,_,_,rfl,rfl,?_⟩
  intro b hb
  obtain ⟨a,ha,hadm,heq⟩ := (mem_project_table (⟨S,C⟩ : ScopedConstraint X D) domains A b).mp hb
  exact (mem_project_table (⟨S,T⟩ : ScopedConstraint X D) domains A b).mpr ⟨a,hsub ha,hadm,heq⟩

end ScopedConstraint

namespace ScopedInstance

structure SameScopeTableEnlargement (P Q : ScopedInstance X D) : Prop where
  vars_eq : P.vars=Q.vars
  domains_eq : ∀ x∈P.vars,P.domains x=Q.domains x
  forward : ∀ c∈P.constraints,∃ d∈Q.constraints,c.TableEnlargement d
  backward : ∀ d∈Q.constraints,∃ c∈P.constraints,c.TableEnlargement d

namespace SameScopeTableEnlargement

variable {P Q : ScopedInstance X D} (h : P.SameScopeTableEnlargement Q)

include h

omit [DecidableEq X] [DecidableEq D] in
theorem occurs_iff (x : X) : P.Occurs x ↔ Q.Occurs x := by
  constructor
  · rintro ⟨c,hc,hx⟩
    obtain ⟨d,hd,he⟩ := h.forward c hc
    exact ⟨d,hd,he.scope_eq ▸ hx⟩
  · rintro ⟨d,hd,hx⟩
    obtain ⟨c,hc,he⟩ := h.backward d hd
    exact ⟨c,hc,he.scope_eq.symm ▸ hx⟩

omit [DecidableEq D] in
theorem fragmented (hp : P.IsFragmented) : Q.IsFragmented := by
  obtain ⟨A,hA,hleft,hright,hsep⟩ := hp
  refine ⟨A,h.vars_eq ▸ hA,?_,?_,?_⟩
  · obtain ⟨x,hx,hocc⟩ := hleft
    exact ⟨x,hx,(h.occurs_iff x).mp hocc⟩
  · obtain ⟨x,hx,hocc⟩ := hright
    exact ⟨x,h.vars_eq ▸ hx,(h.occurs_iff x).mp hocc⟩
  · intro d hd
    obtain ⟨c,hc,he⟩ := h.backward d hd
    rw [←he.scope_eq,←h.vars_eq]
    exact hsep c hc

omit [DecidableEq X] in
theorem valueStep {a b : X×D} (hp : P.ValueStep a b) : Q.ValueStep a b := by
  obtain ⟨c,hc,x,y,hx,hy,hxy⟩ := hp
  obtain ⟨d,hd,he⟩ := h.forward c hc
  obtain ⟨S,C,T,rfl,rfl,hsub⟩ := he
  obtain ⟨row,hrow,hadm,hxrow,hyrow⟩ :=
    (ScopedConstraint.mem_binaryProjection _ P.domains x y a.2 b.2).mp hxy
  refine ⟨⟨S,T⟩,hd,x,y,hx,hy,
    (ScopedConstraint.mem_binaryProjection (⟨S,T⟩ : ScopedConstraint X D) Q.domains x y a.2 b.2).mpr
      ⟨row,hsub hrow,?_,hxrow,hyrow⟩⟩
  intro i
  rw [←h.domains_eq i.val (P.scopes_subset _ hc i.property)]
  exact hadm i

omit [DecidableEq X] in
theorem valueConnected {a b : X×D} (hp : P.ValueConnected a b) : Q.ValueConnected a b := by
  induction hp with
  | refl => exact .refl
  | tail path edge ih => exact ih.tail (h.valueStep edge)

omit [DecidableEq X] in
theorem linked (hp : P.IsLinked) : Q.IsLinked := by
  intro x hx a ha b hb
  have hxP := (h.occurs_iff x).mpr hx
  obtain ⟨c,hc,hxc⟩ := hxP
  have hdom := h.domains_eq x (P.scopes_subset c hc hxc)
  exact h.valueConnected (hp x ⟨c,hc,hxc⟩ a (hdom.symm ▸ ha) b (hdom.symm ▸ hb))

def assignment (a : P.vars→D) : Q.vars→D :=
  fun x => a ⟨x.val,h.vars_eq.symm ▸ x.property⟩

omit [DecidableEq X] [DecidableEq D] in
theorem solution {a : P.vars→D} (ha : a∈P.Solutions) : h.assignment a∈Q.Solutions := by
  constructor
  · intro x
    rw [←h.domains_eq x.val (h.vars_eq.symm ▸ x.property)]
    exact ha.1 ⟨x.val,h.vars_eq.symm ▸ x.property⟩
  · intro d hd
    obtain ⟨c,hc,he⟩ := h.backward d hd
    obtain ⟨S,C,T,rfl,rfl,hsub⟩ := he
    exact hsub (ha.2 _ hc)

omit [DecidableEq X] [DecidableEq D] in
theorem subdirect (hp : P.HasSubdirectSolutions) : Q.HasSubdirectSolutions := by
  intro x a ha
  have hxP : x.val∈P.vars := h.vars_eq.symm ▸ x.property
  have haP : a∈P.domains x.val := (h.domains_eq x.val hxP).symm ▸ ha
  obtain ⟨row,hrow,hx⟩ := hp ⟨x.val,hxP⟩ a haP
  exact ⟨h.assignment row,h.solution hrow,hx⟩

theorem alternatives
    (hp : P.IsFragmented ∨ P.IsLinked ∨ P.HasSubdirectSolutions) :
    Q.IsFragmented ∨ Q.IsLinked ∨ Q.HasSubdirectSolutions := by
  rcases hp with hp|hp|hp
  · exact Or.inl (h.fragmented hp)
  · exact Or.inr (Or.inl (h.linked hp))
  · exact Or.inr (Or.inr (h.subdirect hp))

end SameScopeTableEnlargement
end ScopedInstance

end ImpDichotomy.CSP
