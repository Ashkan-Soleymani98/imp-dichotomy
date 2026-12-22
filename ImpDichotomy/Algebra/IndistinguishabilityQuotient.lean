import ImpDichotomy.Algebra.QuotientRelations

/-!
# The actual indistinguishability quotient is separated

Saturation identifies its quotient relation with the original relation's
membership on any representatives. Therefore indistinguishable quotient
elements are equal. Properness gives a nontrivial quotient in arity at
least two, with no simplicity hypothesis on the original algebra.
-/

namespace ImpDichotomy.Algebra.OperationClone

variable {D : Type} {n k : ℕ} {w : (Fin k → D) → D}

theorem indistinguishableCongruence_saturated
    (hid : IsIdempotent w) {R : Set (Fin (n + 1) → D)}
    (hR : IsSubuniverse (powerOperation w) R)
    (hrefl : TotallyReflexive R) (hsym : TotallySymmetric R)
    (hhomo : commonExtension R (Fin (n + 1)) = R) :
    (indistinguishableCongruence hid hR hrefl hsym hhomo).Saturated R :=
  fun _ _ hrel => indistinguishable_saturation hrefl hsym hhomo hrel

theorem indistinguishabilityQuotient_separated
    (hid : IsIdempotent w) {R : Set (Fin (n + 1) → D)}
    (hR : IsSubuniverse (powerOperation w) R)
    (hrefl : TotallyReflexive R) (hsym : TotallySymmetric R)
    (hhomo : commonExtension R (Fin (n + 1)) = R) :
    let c := indistinguishableCongruence hid hR hrefl hsym hhomo
    ∀ a b : Quotient c.setoid, Indistinguishable (c.relationQuotient R) a b → a = b := by
  let c := indistinguishableCongruence hid hR hrefl hsym hhomo
  have hsat : c.Saturated R := indistinguishableCongruence_saturated hid hR hrefl hsym hhomo
  change ∀ a b : Quotient c.setoid, Indistinguishable (c.relationQuotient R) a b → a = b
  intro a b hab
  have hrel : Indistinguishable R a.out b.out := by
    intro row p q hpq hp hq
    apply (c.relationQuotient_mk_iff hsat row).mp
    apply hab (fun i => Quotient.mk c.setoid (row i)) p q hpq
    · rw [hp]
      exact Quotient.out_eq a
    · rw [hq]
      exact Quotient.out_eq b
  have hquot : Quotient.mk c.setoid a.out = Quotient.mk c.setoid b.out := Quotient.sound hrel
  exact (Quotient.out_eq a).symm.trans (hquot.trans (Quotient.out_eq b))

theorem indistinguishabilityQuotient_nontrivial
    (hid : IsIdempotent w) {R : Set (Fin (n + 1) → D)}
    (hR : IsSubuniverse (powerOperation w) R)
    (hrefl : TotallyReflexive R) (hsym : TotallySymmetric R)
    (hhomo : commonExtension R (Fin (n + 1)) = R)
    (hh : 2 ≤ n + 1) (hproper : R ≠ Set.univ) :
    Nontrivial (Quotient (indistinguishableCongruence hid hR hrefl hsym hhomo).setoid) := by
  classical
  have hnot : ¬ ∀ a b : D, Indistinguishable R a b := by
    intro hfull
    apply hproper
    apply Set.Subset.antisymm (Set.subset_univ _)
    intro row _
    let p : Fin (n + 1) := ⟨0, by omega⟩
    let q : Fin (n + 1) := ⟨1, by omega⟩
    have hpq : p ≠ q := by
      intro h
      have hv := congrArg Fin.val h
      simp only [p, q] at hv
      omega
    exact hfull (row p) (row q) row p q hpq rfl rfl
  push_neg at hnot
  obtain ⟨a, b, hab⟩ := hnot
  refine ⟨⟨Quotient.mk _ a, Quotient.mk _ b, ?_⟩⟩
  intro heq
  exact hab (Quotient.exact heq)

end ImpDichotomy.Algebra.OperationClone
