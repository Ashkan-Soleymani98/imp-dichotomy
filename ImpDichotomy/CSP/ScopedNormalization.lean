import ImpDichotomy.CSP.ScopedProjectionPaths
import ImpDichotomy.CSP.ScopedFibers

/-! # Irrelevance of domain-function values outside the actual variable set -/

namespace ImpDichotomy.CSP.ScopedInstance

variable {n : ℕ} {D : Type} [DecidableEq D]

theorem withDomains_solution_iff (P : ScopedInstance (Fin n) D) (domains : Domains (Fin n) D)
    (hdom : ∀ x ∈ P.vars, domains x = P.domains x) (φ : P.vars → D) :
    φ ∈ (P.withDomains domains).Solutions ↔ φ ∈ P.Solutions := by
  constructor
  · rintro ⟨hφ, hcs⟩
    exact ⟨fun x => hdom x.val x.property ▸ hφ x, hcs⟩
  · rintro ⟨hφ, hcs⟩
    refine ⟨?_, hcs⟩
    intro x
    change φ x ∈ domains x.val
    rw [hdom x.val x.property]
    exact hφ x

theorem withDomains_valueStep_iff (P : ScopedInstance (Fin n) D) (domains : Domains (Fin n) D)
    (hdom : ∀ x ∈ P.vars, domains x = P.domains x) (u v : Fin n × D) :
    (P.withDomains domains).ValueStep u v ↔ P.ValueStep u v := by
  constructor
  · rintro ⟨c, hc, x, y, hx, hy, hab⟩
    refine ⟨c, hc, x, y, hx, hy, ?_⟩
    change (u.2, v.2) ∈ c.binaryProjection domains x y at hab
    rwa [c.binaryProjection_domains_congr (fun q => hdom q.val (P.scopes_subset c hc q.property)) x y] at hab
  · rintro ⟨c, hc, x, y, hx, hy, hab⟩
    refine ⟨c, hc, x, y, hx, hy, ?_⟩
    change (u.2, v.2) ∈ c.binaryProjection domains x y
    rwa [c.binaryProjection_domains_congr (fun q => hdom q.val (P.scopes_subset c hc q.property)) x y]

theorem withDomains_valueConnected_iff (P : ScopedInstance (Fin n) D) (domains : Domains (Fin n) D)
    (hdom : ∀ x ∈ P.vars, domains x = P.domains x) (u v : Fin n × D) :
    (P.withDomains domains).ValueConnected u v ↔ P.ValueConnected u v := by
  constructor
  · intro h
    induction h with
    | refl => exact .refl
    | tail huv hvw ih => exact ih.tail ((P.withDomains_valueStep_iff domains hdom _ _).mp hvw)
  · intro h
    induction h with
    | refl => exact .refl
    | tail huv hvw ih => exact ih.tail ((P.withDomains_valueStep_iff domains hdom _ _).mpr hvw)

theorem withDomains_linked_iff (P : ScopedInstance (Fin n) D) (domains : Domains (Fin n) D)
    (hdom : ∀ x ∈ P.vars, domains x = P.domains x) :
    (P.withDomains domains).IsLinked ↔ P.IsLinked := by
  have hactive (x : Fin n) (hx : P.Occurs x) : x ∈ P.vars := by
    obtain ⟨c, hc, hxc⟩ := hx
    exact P.scopes_subset c hc hxc
  constructor
  · intro h x hx a ha b hb
    have ha' : a ∈ domains x := (hdom x (hactive x hx)).symm ▸ ha
    have hb' : b ∈ domains x := (hdom x (hactive x hx)).symm ▸ hb
    exact (P.withDomains_valueConnected_iff domains hdom _ _).mp (h x hx a ha' b hb')
  · intro h x hx a ha b hb
    have ha' : a ∈ P.domains x := hdom x (hactive x hx) ▸ ha
    have hb' : b ∈ P.domains x := hdom x (hactive x hx) ▸ hb
    exact (P.withDomains_valueConnected_iff domains hdom _ _).mpr (h x hx a ha' b hb')

theorem withDomains_subdirectSolutions_iff (P : ScopedInstance (Fin n) D) (domains : Domains (Fin n) D)
    (hdom : ∀ x ∈ P.vars, domains x = P.domains x) :
    (P.withDomains domains).HasSubdirectSolutions ↔ P.HasSubdirectSolutions := by
  constructor
  · intro h x a ha
    have ha' : a ∈ domains x.val := (hdom x.val x.property).symm ▸ ha
    obtain ⟨φ, hφ, hroot⟩ := h x a ha'
    exact ⟨φ, (P.withDomains_solution_iff domains hdom φ).mp hφ, hroot⟩
  · intro h x a ha
    obtain ⟨φ, hφ, hroot⟩ := h x a (hdom x.val x.property ▸ ha)
    exact ⟨φ, (P.withDomains_solution_iff domains hdom φ).mpr hφ, hroot⟩

theorem normalized_projectedSubinstance (Q P : ScopedInstance (Fin n) D)
    (h : Q.IsProjectedSubinstance P) : (Q.withDomains P.domains).IsProjectedSubinstance P :=
  ⟨h.1, fun _ _ => rfl, h.2.2⟩

end ImpDichotomy.CSP.ScopedInstance
