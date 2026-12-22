import ImpDichotomy.CSP.PCFullFiberInterpolation

/-! # Zhuk Lemma 7.18 with an actual binary absorbing term

The finite interpolation matrix supplies one syntactic term. Its two
constant blocks are identified with the two binary variables. For a
universal right fiber, arbitrary left values can be assigned in that
block; a preimage for the exceptional right input fills the other block.
Compatibility then proves both absorption directions.
-/

namespace ImpDichotomy.CSP.AlgebraicReductions

open Algebra

variable {D E : Type} [Fintype D] {r : ℕ}

theorem pc_full_fibers_binary_absorb
    {wD : (Fin r → D) → D} {wE : (Fin r → E) → E}
    (hw : IsSpecialWeakNearUnanimity wD) (hpc : PolynomiallyComplete wD)
    (hno : NoProperBinaryAbsorber wD) (hnc : NoProperCenter wD)
    {R : Set (D × E)} (hR : CompatibleRelation wD wE R) (hsub : IsSubdirect R) :
    BinaryAbsorbs wE Set.univ {b | ∀ a : D, (a,b) ∈ R} := by
  classical
  let C : Set E := {b | ∀ a : D, (a,b) ∈ R}
  have hclosed : IsSubuniverse wE C := by
    intro args hargs a
    have h := hR (fun _ => a) args (fun i => hargs i a)
    simpa only [hw.1.1 a] using h
  rcases subsingleton_or_nontrivial D with hsmall | hlarge
  · have hCfull : C = Set.univ := by
      apply Set.eq_univ_of_forall
      intro b a
      obtain ⟨a',ha'b⟩ := hsub.2 b
      exact (Subsingleton.elim a' a) ▸ ha'b
    change BinaryAbsorbs wE Set.univ C
    rw [hCfull]
    exact ⟨Set.subset_univ _,isSubuniverse_univ _,isSubuniverse_univ _,.var 0,
      fun _ _ _ _ => trivial⟩
  · obtain ⟨term,hterm⟩ := PCFullFiber.exists_interpolating_term hw hpc hno hnc
    let binary : AlgebraTerm r (Fin 2) :=
      term.substitute (fun column => .var (if column.1 then 1 else 0))
    have oriented (side : Bool) (d c : E) (hc : c ∈ C) :
        term.eval wE (fun column => if column.1 = side then d else c) ∈ C := by
      intro a
      obtain ⟨a',ha'd⟩ := hsub.2 d
      have hinput (column : PCFullFiber.Column D) :
          (PCFullFiber.matrix column (side,a',a), if column.1 = side then d else c) ∈ R := by
        by_cases hs : column.1 = side
        · simpa only [PCFullFiber.matrix,if_pos hs] using ha'd
        · simpa only [if_neg hs] using hc (PCFullFiber.matrix column (side,a',a))
      have h := hR.term_mem term (fun column => PCFullFiber.matrix column (side,a',a))
        (fun column => if column.1 = side then d else c) hinput
      rwa [hterm side a' a] at h
    have hleft (d c : E) (hc : c ∈ C) : binary.eval wE ![d,c] ∈ C := by
      have h := oriented false d c hc
      change (term.substitute _).eval wE ![d,c] ∈ C
      rw [AlgebraTerm.eval_substitute]
      convert h using 1
      congr 1
      funext column
      cases column with
      | mk side value => cases side <;> rfl
    have hright (d c : E) (hc : c ∈ C) : binary.eval wE ![c,d] ∈ C := by
      have h := oriented true d c hc
      change (term.substitute _).eval wE ![c,d] ∈ C
      rw [AlgebraTerm.eval_substitute]
      convert h using 1
      congr 1
      funext column
      cases column with
      | mk side value => cases side <;> rfl
    refine ⟨Set.subset_univ _,isSubuniverse_univ _,hclosed,binary,?_⟩
    intro args _ exception hgood
    have hargs : (![args 0,args 1] : Fin 2 → E) = args := by
      funext i
      fin_cases i <;> rfl
    fin_cases exception
    · have h := hleft (args 0) (args 1) (hgood 1 (by decide))
      rwa [hargs] at h
    · have h := hright (args 1) (args 0) (hgood 0 (by decide))
      rwa [hargs] at h

end ImpDichotomy.CSP.AlgebraicReductions
