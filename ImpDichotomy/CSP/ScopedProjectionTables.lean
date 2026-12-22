import ImpDichotomy.CSP.ScopedCyclePaths

/-! # Exact binary relations and consistency of projected finite tables -/

namespace ImpDichotomy.CSP

variable {X D : Type} [DecidableEq X] [DecidableEq D]

namespace ScopedConstraint

theorem admissible_domains_congr (c : ScopedConstraint X D) {A B : Domains X D}
    (h : ∀ x : c.scope, A x.val = B x.val) (a : c.scope → D) :
    c.Admissible A a ↔ c.Admissible B a := by
  simp only [Admissible, h]

theorem admissibleTable_domains_congr (c : ScopedConstraint X D) {A B : Domains X D}
    (h : ∀ x : c.scope, A x.val = B x.val) : c.admissibleTable A = c.admissibleTable B := by
  ext a
  simp only [mem_admissibleTable, c.admissible_domains_congr h a]

theorem binaryProjection_domains_congr (c : ScopedConstraint X D) {A B : Domains X D}
    (h : ∀ x : c.scope, A x.val = B x.val) (x y : c.scope) :
    c.binaryProjection A x y = c.binaryProjection B x y := by
  simp only [binaryProjection, c.admissibleTable_domains_congr h]

theorem isSubdirect_domains_congr (c : ScopedConstraint X D) {A B : Domains X D}
    (h : ∀ x : c.scope, A x.val = B x.val) : c.IsSubdirect A ↔ c.IsSubdirect B := by
  simp only [IsSubdirect, h, c.admissible_domains_congr h]

theorem project_binaryProjection (c : ScopedConstraint X D) (domains : Domains X D)
    (A : Finset X) (x y : (c.project domains A).scope) :
    (c.project domains A).binaryProjection domains x y =
      c.binaryProjection domains
        ⟨x.val, (Finset.mem_inter.mp x.property).1⟩ ⟨y.val, (Finset.mem_inter.mp y.property).1⟩ := by
  ext ab
  rcases ab with ⟨a, b⟩
  rw [mem_binaryProjection, mem_binaryProjection]
  constructor
  · rintro ⟨u, hu, hadm, hux, huy⟩
    obtain ⟨v, hv, hvadm, heq⟩ := (c.mem_project_table domains A u).mp hu
    exact ⟨v, hv, hvadm, (heq x).trans hux, (heq y).trans huy⟩
  · rintro ⟨u, hu, hadm, hux, huy⟩
    let v : (c.project domains A).scope → D :=
      fun q => u ⟨q.val, (Finset.mem_inter.mp q.property).1⟩
    have hv : v ∈ (c.project domains A).table :=
      (c.mem_project_table domains A v).mpr ⟨u, hu, hadm, fun _ => rfl⟩
    exact ⟨v, hv, c.project_table_admissible domains A hv, hux, huy⟩

theorem project_isSubdirect (c : ScopedConstraint X D) (domains : Domains X D)
    (A : Finset X) (hc : c.IsSubdirect domains) : (c.project domains A).IsSubdirect domains := by
  intro x a ha
  obtain ⟨u, hu, hadm, hux⟩ := hc ⟨x.val, (Finset.mem_inter.mp x.property).1⟩ a ha
  let v : (c.project domains A).scope → D :=
    fun q => u ⟨q.val, (Finset.mem_inter.mp q.property).1⟩
  have hv : v ∈ (c.project domains A).table :=
    (c.mem_project_table domains A v).mpr ⟨u, hu, hadm, fun _ => rfl⟩
  exact ⟨v, hv, c.project_table_admissible domains A hv, hux⟩

end ScopedConstraint

namespace ScopedInstance

theorem projectedSubinstance_oneConsistent (Q P : ScopedInstance X D)
    (h : Q.IsProjectedSubinstance P) (hone : P.IsOneConsistent) : Q.IsOneConsistent := by
  intro c' hc'
  have hdom (x : c'.scope) : Q.domains x.val = P.domains x.val := h.2.1 x.val (Q.scopes_subset c' hc' x.property)
  apply (c'.isSubdirect_domains_congr hdom).mpr
  obtain ⟨c, hc, A, rfl⟩ := h.2.2 c' hc'
  exact c.project_isSubdirect P.domains A (hone c hc)

end ScopedInstance

end ImpDichotomy.CSP
