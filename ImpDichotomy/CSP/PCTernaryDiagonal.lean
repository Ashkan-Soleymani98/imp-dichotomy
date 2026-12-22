import ImpDichotomy.CSP.PCBinaryFactors

/-! # Diagonal surjectivity for an actual ternary PC relation

If the first coordinate depends on either other coordinate, a diagonal
witness has the required first value by uniqueness. Otherwise both such
binary projections are full, and actual binary decomposition combines
the desired first value with an existing diagonal pair.
-/

namespace ImpDichotomy.CSP.AlgebraicReductions

open Algebra Relations

variable {D : Type} [Fintype D] {r : ℕ}

theorem pc_ternary_diagonal_surjective
    {w : (Fin r → D) → D} (hw : IsSpecialWeakNearUnanimity w)
    (hpc : PolynomiallyComplete w) (hno : NoProperBinaryAbsorber w) (hnc : NoProperCenter w)
    {R : Set (Fin 3 → D)} (hR : IsSubuniverse (powerOperation w) R)
    (hsub : IsSubdirectRelation R) (hdiag : ∀ b : D, ∃ a, ![a,b,b] ∈ R) :
    ∀ a : D, ∃ b, ![a,b,b] ∈ R := by
  classical
  intro a
  obtain ⟨row,hrow,hrowa⟩ := hsub 0 a
  by_cases h01 : binaryProjection R 0 1 = Set.univ
  · by_cases h02 : binaryProjection R 0 2 = Set.univ
    · let b := row 1
      obtain ⟨d,hd⟩ := hdiag b
      obtain ⟨r01,hr01,h01a,h01b⟩ := (h01.symm ▸ Set.mem_univ (a,b) : (a,b) ∈ binaryProjection R 0 1)
      obtain ⟨r02,hr02,h02a,h02b⟩ := (h02.symm ▸ Set.mem_univ (a,b) : (a,b) ∈ binaryProjection R 0 2)
      refine ⟨b,?_⟩
      apply pc_subdirect_binary_decomposable (fun _ : Fin 3 => w) (fun _ => hw)
        (fun _ => hno) (fun _ => hnc) (fun _ _ _ => Or.inl hpc) hR ⟨row,hrow⟩ hsub ![a,b,b]
      intro i j
      fin_cases i <;> fin_cases j
      · exact ⟨row,hrow,hrowa,hrowa⟩
      · exact ⟨r01,hr01,h01a,h01b⟩
      · exact ⟨r02,hr02,h02a,h02b⟩
      · exact ⟨r01,hr01,h01b,h01a⟩
      · exact ⟨![d,b,b],hd,rfl,rfl⟩
      · exact ⟨![d,b,b],hd,rfl,rfl⟩
      · exact ⟨r02,hr02,h02b,h02a⟩
      · exact ⟨![d,b,b],hd,rfl,rfl⟩
      · exact ⟨![d,b,b],hd,rfl,rfl⟩
    · have hf := pc_subdirect_functional_of_proper hw hw hpc hno hnc
        (binaryProjection_compatible (fun _ : Fin 3 => w) hR 0 2) (hsub.binaryProjection 0 2) h02
      obtain ⟨d,hd⟩ := hdiag (row 2)
      have hda : d = a := (hf (row 2)).unique ⟨![d,row 2,row 2],hd,rfl,rfl⟩
        ⟨row,hrow,hrowa,rfl⟩
      exact ⟨row 2,hda ▸ hd⟩
  · have hf := pc_subdirect_functional_of_proper hw hw hpc hno hnc
      (binaryProjection_compatible (fun _ : Fin 3 => w) hR 0 1) (hsub.binaryProjection 0 1) h01
    obtain ⟨d,hd⟩ := hdiag (row 1)
    have hda : d = a := (hf (row 1)).unique ⟨![d,row 1,row 1],hd,rfl,rfl⟩
      ⟨row,hrow,hrowa,rfl⟩
    exact ⟨row 1,hda ▸ hd⟩

end ImpDichotomy.CSP.AlgebraicReductions
