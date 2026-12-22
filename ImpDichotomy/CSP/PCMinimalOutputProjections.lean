import ImpDichotomy.CSP.PCOutputProjections

/-! # Full Zhuk Lemma 8.4 for actual finite native formulas

If the original displayed tuple has a full image, the minimally
PC-restricted displayed relation is either empty or the whole product of
the displayed reduced domains. Repeated variables retain precisely the
source's full-image hypothesis. The proof first constructs a genuine PC
subuniverse in the product algebra, then uses the proved Cartesian
factorization and the literal coordinate minimality. Empty output lists,
repeated output names, and false nullary tables are not suppressed.
-/

namespace ImpDichotomy.CSP.Heterogeneous

open Algebra AlgebraicReductions

variable {X J : Type} [Fintype X] [Fintype J]
  {A : X → Type} [∀ x, Fintype (A x)] {m r : ℕ}

theorem System.minimal_pc_restricted_output_projection
    (P : System X A m) {w : ∀ x, (Fin r → A x) → A x}
    (hP : P.PreservedBy w) (hw : ∀ x, IsSpecialWeakNearUnanimity (w x))
    (hone : P.IsOneConsistentOn (fun _ => Set.univ))
    (hrepeated : ∀ x, P.RepeatedVariable x → ∀ b : A x, ∃ a ∈ P.Solutions, a x = b)
    (C : ∀ x, Set (A x)) (hC : ∀ x, IsPCSubuniverse (w x) (C x))
    (out : J → X)
    (hfull : ∀ b : ∀ j, A (out j), ∃ a ∈ P.Solutions, ∀ j, a (out j) = b j)
    (hno : ∀ j, NoProperBinaryAbsorber (w (out j)))
    (hnc : ∀ j, NoProperCenter (w (out j)))
    (hmin : ∀ j, IsMinimalNonemptySubuniverseOf (IsPCSubuniverse (w (out j))) (C (out j)))
    (hne : (restrictedOutputProjection C P.Solutions out).Nonempty) :
    restrictedOutputProjection C P.Solutions out = {b | ∀ j, b j ∈ C (out j)} := by
  classical
  have hPC := P.nonempty_pc_restricted_output_projection hP hw hone hrepeated C hC
    out hfull hno hnc hne
  obtain ⟨E,hE,hEq⟩ := hPC.product_factors (fun j => w (out j))
    (fun j => hw (out j)) hno hnc
  obtain ⟨base,hbase⟩ := hne
  have hbaseE : ∀ j, base j ∈ E j := by
    rw [hEq] at hbase
    exact hbase
  have hfactor : ∀ j, E j = C (out j) := by
    intro j
    apply (hmin j).2.2 _ ⟨base j,hbaseE j⟩ _ (hE j)
    intro b hb
    let row := Function.update base j b
    have hrow : row ∈ restrictedOutputProjection C P.Solutions out := by
      rw [hEq]
      intro k
      by_cases hkj : k = j
      · subst k; simpa only [row,Function.update_self] using hb
      · simpa only [row,Function.update_of_ne hkj] using hbaseE k
    obtain ⟨a,_,haC,harow⟩ := hrow
    have hj := harow j
    rw [show row j = b from Function.update_self j b base] at hj
    exact hj ▸ haC (out j)
  rw [hEq]
  ext b
  simp only [Set.mem_setOf_eq,hfactor]

theorem System.minimal_pc_restricted_output_empty_or_full
    (P : System X A m) {w : ∀ x, (Fin r → A x) → A x}
    (hP : P.PreservedBy w) (hw : ∀ x, IsSpecialWeakNearUnanimity (w x))
    (hone : P.IsOneConsistentOn (fun _ => Set.univ))
    (hrepeated : ∀ x, P.RepeatedVariable x → ∀ b : A x, ∃ a ∈ P.Solutions, a x = b)
    (C : ∀ x, Set (A x)) (hC : ∀ x, IsPCSubuniverse (w x) (C x))
    (out : J → X)
    (hfull : ∀ b : ∀ j, A (out j), ∃ a ∈ P.Solutions, ∀ j, a (out j) = b j)
    (hno : ∀ j, NoProperBinaryAbsorber (w (out j)))
    (hnc : ∀ j, NoProperCenter (w (out j)))
    (hmin : ∀ j, IsMinimalNonemptySubuniverseOf (IsPCSubuniverse (w (out j))) (C (out j))) :
    restrictedOutputProjection C P.Solutions out = ∅ ∨
      restrictedOutputProjection C P.Solutions out = {b | ∀ j, b j ∈ C (out j)} := by
  classical
  by_cases hne : (restrictedOutputProjection C P.Solutions out).Nonempty
  · exact Or.inr (P.minimal_pc_restricted_output_projection hP hw hone hrepeated C hC
      out hfull hno hnc hmin hne)
  · exact Or.inl (Set.not_nonempty_iff_eq_empty.mp hne)

end ImpDichotomy.CSP.Heterogeneous
