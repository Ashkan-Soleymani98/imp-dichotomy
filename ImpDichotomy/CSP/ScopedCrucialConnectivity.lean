import ImpDichotomy.CSP.ScopedDomainSystems
import ImpDichotomy.CSP.NativeScopedFragmentation

/-! # Native cruciality excludes fragmentation on the literal original names -/

namespace ImpDichotomy.CSP.ScopedInstance

open Algebra Heterogeneous

variable {X D : Type} [DecidableEq X] [DecidableEq D] {r : ℕ} {w : (Fin r→D)→D}

theorem domainSystem_occurs_iff_scoped (P : ScopedInstance X D) (A : ClosedDomains (X := X) w) (x : P.vars) :
    (P.domainSystem A).Occurs x ↔ P.Occurs x.val := by
  constructor
  · rintro ⟨⟨⟨j,i⟩,hi⟩⟩
    exact ⟨P.constraints.get j,List.get_mem _ j,(congrArg Subtype.val hi) ▸ i.property⟩
  · rintro ⟨c,hc,hx⟩
    obtain ⟨j,rfl⟩ := List.mem_iff_get.mp hc
    exact ⟨⟨⟨j,⟨x.val,hx⟩⟩,Subtype.ext rfl⟩⟩

theorem not_fragmented_of_domainSystem_crucial (P : ScopedInstance X D) (A : ClosedDomains (X := X) w)
    {k : ℕ} {v : ∀x : P.vars,(Fin k→(A.domains x.val : Set D))→(A.domains x.val : Set D)}
    {B : ∀x : P.vars,Set (A.domains x.val : Set D)}
    (hcr : (P.domainSystem A).IsCrucial v B) : ¬P.IsFragmented := by
  rintro ⟨region,hvars,⟨x,hx,hxocc⟩,⟨y,hy,hyocc⟩,hsep⟩
  let x' : P.vars := ⟨x,hvars hx⟩
  let y' : P.vars := ⟨y,(Finset.mem_sdiff.mp hy).1⟩
  obtain ⟨path⟩ := hcr.path_between_occurring
    ((P.domainSystem_occurs_iff_scoped A x').mpr hxocc) ((P.domainSystem_occurs_iff_scoped A y').mpr hyocc)
  let side : Set P.vars := {z | z.val∈region}
  have hsplit : ∀j,(∀i : ((P.domainSystem A).constraint j).Index,
      ((P.domainSystem A).constraint j).scope i∈side) ∨
      (∀i : ((P.domainSystem A).constraint j).Index,((P.domainSystem A).constraint j).scope i∉side) := by
    intro j
    rcases hsep (P.constraints.get j) (List.get_mem _ _) with h | h
    · exact Or.inl (fun i => h i.property)
    · exact Or.inr (fun i => (Finset.mem_sdiff.mp (h i.property)).2)
  have hins : y'∈side := (path.sameSide_of_separated_scopes side hsplit).mp hx
  exact (Finset.mem_sdiff.mp hy).2 hins

end ImpDichotomy.CSP.ScopedInstance
