import ImpDichotomy.Complexity.MachineScopedDomainUpdate

/-! # Exact source semantics and strictly decreasing mass for domain updates -/

namespace ImpDichotomy.Complexity.ScopedDomainUpdateMachine

open Algorithm

variable {D : Type} [Fintype D] [DecidableEq D] {n : ℕ}

def updatedDomains (P : CSP.ScopedInstance (Fin n) D) (x : Fin n) (values : Finset D) : CSP.Domains (Fin n) D :=
  fun y => if y=x then values else P.domains y

theorem domains_canonical (P : CSP.ScopedInstance (Fin n) D) (x : Fin n) (values : Finset D) :
    domains (List.ofFn P.domains,(x.val,values))=List.ofFn (updatedDomains P x values) := by
  rw [domains,RationalRowMachine.mapFrom_ofFn]
  apply congrArg List.ofFn
  funext y
  by_cases hy : y=x
  · simp only [entry,Nat.zero_add,updatedDomains,hy,if_true]
  · have hval : y.val≠x.val := fun h => hy (Fin.ext h)
    simp only [entry,Nat.zero_add,updatedDomains,hy,hval,if_false]

theorem update_represents (P : CSP.ScopedInstance (Fin n) D) (raw : ScopedInstanceMachine.Data (D := D))
    (hraw : ScopedInstanceMachine.Represents P raw) (x : Fin n) (values : Finset D) :
    ScopedInstanceMachine.Represents (P.withDomains (updatedDomains P x values)) (update (raw,(x.val,values))) := by
  refine ⟨hraw.1,?_,hraw.2.2⟩
  change domains (raw.2.1,(x.val,values))=List.ofFn (updatedDomains P x values)
  rw [hraw.2.1,domains_canonical]

theorem updatedDomains_subset (P : CSP.ScopedInstance (Fin n) D) (x : Fin n) (values : Finset D)
    (hvalues : values⊆P.domains x) : ∀y,updatedDomains P x values y⊆P.domains y := by
  intro y
  by_cases hy : y=x
  · simpa only [updatedDomains,hy,if_true] using hvalues
  · simp only [updatedDomains,hy,if_false]
    exact Finset.Subset.refl _

theorem updatedDomains_isSubuniverse {m : ℕ} (P : CSP.ScopedInstance (Fin n) D) (x : Fin n) (values : Finset D)
    (w : (Fin m → D) → D) (hclosed : ∀y,Algebra.IsSubuniverse w (P.domains y : Set D))
    (hvalues : Algebra.IsSubuniverse w (values : Set D)) :
    ∀y,Algebra.IsSubuniverse w (updatedDomains P x values y : Set D) := by
  intro y
  by_cases hy : y=x
  · simpa only [updatedDomains,hy,if_true] using hvalues
  · simpa only [updatedDomains,hy,if_false] using hclosed y

theorem update_solutions_eq (P : CSP.ScopedInstance (Fin n) D) (x : P.vars) (values : Finset D)
    (hvalues : values⊆P.domains x.val) (hkeep : ∀φ∈P.Solutions,φ x∈values) :
    (P.withDomains (updatedDomains P x.val values)).Solutions=P.Solutions := by
  apply Set.ext
  intro φ
  constructor
  · rintro ⟨hdom,hsol⟩
    exact ⟨fun y => updatedDomains_subset P x.val values hvalues y.val (hdom y),hsol⟩
  · intro hφ
    refine ⟨?_,hφ.2⟩
    intro y
    change φ y∈updatedDomains P x.val values y.val
    by_cases hy : y.val=x.val
    · have heq : y=x := Subtype.ext hy
      simp only [updatedDomains,hy,if_true]
      exact heq.symm ▸ hkeep φ hφ
    · simpa only [updatedDomains,hy,if_false] using hφ.1 y

theorem updatedDomains_mass_lt (P : CSP.ScopedInstance (Fin n) D) (x : Fin n) (values : Finset D)
    (hvalues : values⊂P.domains x) : CSP.domainMass (updatedDomains P x values)<CSP.domainMass P.domains := by
  apply Finset.sum_lt_sum
  · intro y _
    exact Finset.card_le_card (updatedDomains_subset P x values hvalues.subset y)
  · refine ⟨x,Finset.mem_univ _,?_⟩
    simpa only [updatedDomains,if_true] using Finset.card_lt_card hvalues

end ImpDichotomy.Complexity.ScopedDomainUpdateMachine
