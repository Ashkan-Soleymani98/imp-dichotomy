import ImpDichotomy.CSP.ReductionStrategy

/-!
# The fixed-term absorbing case in the strategy interface

Zhuk Definition 6.5 defines a minimal absorbing reduction relative to its
common term (1704.01914v11, line 997). The existing checked fixed-term
theorem therefore supplies exactly this case of Theorem 9.3. Values at
unused ambient variables are patched back to the supplied upper bound;
actual constraint scopes are contained in the occurring variable set.
-/

namespace ImpDichotomy.CSP.ScopedInstance.ReductionStrategy

open Algebra AlgebraicReductions

variable {X D : Type} [DecidableEq X] [Fintype D] {r : ℕ}
    {w : (Fin r → D) → D} {P : ScopedInstance X D}

theorem exists_minimal_absorbing_of_type (S : ReductionStrategy P w)
    (hconstraints : ∀ c ∈ P.constraints,
      IsSubuniverse (powerOperation w) (c.table : Set (c.scope → D)))
    (top : ClosedDomains (X := X) w)
    (htop : HasReductionType P .absorbing (S.stages (Fin.last S.length)) top)
    (htopNe : (P.withDomains top.domains).NonemptyDomains) :
    ∃ G : ClosedDomains (X := X) w,
      (∀ x, G.domains x ⊆ top.domains x) ∧
      IsMinimalReductionOfType P .absorbing (S.stages (Fin.last S.length)) G ∧
      (P.withDomains G.domains).IsOneConsistent ∧ (P.withDomains G.domains).NonemptyDomains := by
  classical
  let A := S.stages (Fin.last S.length)
  obtain ⟨term, hterm⟩ := htop.2
  let upper : Domains X D := fun x => if x ∈ P.vars then top.domains x else A.domains x
  have hupperSub (x : X) : upper x ⊆ A.domains x := by
    dsimp only [upper]
    split_ifs with hx
    · exact htop.1 x
    · exact Finset.Subset.refl _
  have hupperClosed (x : X) : IsSubuniverse w (upper x : Set D) := by
    dsimp only [upper]
    split_ifs
    · exact top.closed x
    · exact A.closed x
  have hupperNe (x : X) (hx : x ∈ P.vars) : (upper x).Nonempty := by
    simpa only [upper, if_pos hx] using htopNe x hx
  have hupperTerm (x : X) : AbsorbsWith w (A.domains x : Set D) (upper x : Set D) term := by
    dsimp only [upper]
    split_ifs with hx
    · exact hterm x hx
    · intro args hargs _ _
      exact (A.closed x).term_mem term args hargs
  obtain ⟨raw, hrawSub, hrawSupported, hrawNe, hrawClosed, hrawTerm, hrawMin⟩ :=
    P.exists_minimal_oneConsistent_absorbing_reduction A.domains upper term
      (S.oneConsistent (Fin.last S.length)) A.closed hupperClosed hconstraints
      hupperSub hupperNe hupperTerm
  let G : ClosedDomains (X := X) w :=
    { domains := fun x => if x ∈ P.vars then raw x else top.domains x
      closed := by
        intro x
        split_ifs
        · exact hrawClosed x
        · exact top.closed x }
  have hGSub : ∀ x, G.domains x ⊆ top.domains x := by
    intro x
    by_cases hx : x ∈ P.vars
    · simpa only [G, upper, if_pos hx] using hrawSub x
    · simp only [G, if_neg hx]
      exact Finset.Subset.refl _
  have hGs : (P.withDomains G.domains).IsOneConsistent := by
    intro c hc root a ha
    have hx := P.scopes_subset c hc root.property
    change a ∈ G.domains root.val at ha
    have ha' : a ∈ raw root.val := by simpa only [G, if_pos hx] using ha
    obtain ⟨z, hz, hzdom, hzroot⟩ := hrawSupported c hc root a ha'
    refine ⟨z, hz, ?_, hzroot⟩
    intro q
    change z q ∈ G.domains q.val
    have hq : z q ∈ raw q.val := hzdom q
    simpa only [G, if_pos (P.scopes_subset c hc q.property)] using hq
  have hGne : (P.withDomains G.domains).NonemptyDomains := by
    intro x hx
    change x ∈ P.vars at hx
    change (G.domains x).Nonempty
    have hraw : (raw x).Nonempty := hrawNe x hx
    simpa only [G, if_pos hx] using hraw
  have hGtype : HasReductionType P .absorbing A G := by
    refine ⟨fun x => (hGSub x).trans (htop.1 x), term, ?_⟩
    intro x hx
    simpa only [G, if_pos hx] using hrawTerm x
  have hGminimal : IsMinimalReductionOfType P .absorbing A G := by
    refine ⟨hGtype, term, ?_⟩
    intro x hx
    simpa only [G, if_pos hx] using hrawMin x hx
  exact ⟨G, hGSub, hGminimal, hGs, hGne⟩

end ImpDichotomy.CSP.ScopedInstance.ReductionStrategy
