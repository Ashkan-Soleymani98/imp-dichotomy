import ImpDichotomy.Algebra.RichParallelogram

/-!
# Closing the genuine rich branch

For a non-PC special WNU the checked initial split either supplies an
actual invariant of non-power cardinality, or supplies a concrete abelian
group on the same universe in which w is the sum of its inputs. The
group branch is fully proved, including all substitutes for the
Rosenberg-dependent steps of Zhuk1501.04597 Theorem 6.7. The non-power
branch still needs the separate homogeneous-relation classification.
-/

namespace ImpDichotomy.Algebra.OperationClone

variable {D : Type} [Fintype D] [Nontrivial D] {k : ℕ}

theorem nonpower_or_abelian_sum (w : (Fin k → D) → D)
    (hw : IsSpecialWeakNearUnanimity w) (hnotpc : ¬ PolynomiallyComplete w) :
    (∃ n : ℕ, ∃ R : Set (Fin n → D),
      IsSubuniverse (powerOperation w) R ∧ (∀ d, (fun _ : Fin n => d) ∈ R) ∧
      ¬ ∃ e : ℕ, R.ncard = Fintype.card D ^ e) ∨
    (∃ group : AddCommGroup D, letI := group; w = sumOperation) := by
  rcases nonpower_or_rich_reflexive_full_branch w hnotpc with hbad | ⟨hfull, hrich⟩
  · exact Or.inl hbad
  right
  obtain ⟨n, R, hn, hR, hconstant, hRich⟩ := hrich
  obtain ⟨T, hT, hclosed⟩ := exists_stronglyRich_ternary_slice hn hRich hR hw.1.1
  let zero : D := Classical.arbitrary D
  refine ⟨richAddCommGroup hT hclosed hw.1.1 hfull zero zero, ?_⟩
  exact rich_special_wnu_eq_sum hT hclosed hw hfull zero zero

end ImpDichotomy.Algebra.OperationClone
