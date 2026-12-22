import ImpDichotomy.CSP.PCBinaryFactors

/-! # The actual finite interpolation matrix in Zhuk Lemma 7.18

Rows contain one constant block and one block enumerating every carrier
element, with one extra distinguished value. The generated relation is
subdirect. Any proper binary projection would be a bijection, which the
displayed generator columns rule out. The proved PC binary decomposition
therefore supplies an actual syntactic term with the required outputs.
-/

namespace ImpDichotomy.CSP.AlgebraicReductions.PCFullFiber

open Algebra Relations

variable {D : Type} {r : ℕ}

abbrev Row (D : Type) := Bool × D × D
abbrev Column (D : Type) := Bool × Option D

def matrix (column : Column D) (row : Row D) : D :=
  if column.1 = row.1 then row.2.1 else column.2.getD row.2.2

def closure (w : (Fin r → D) → D) : Set (Row D → D) :=
  Set.range (fun term : AlgebraTerm r (Column D) => term.eval (powerOperation w) matrix)

theorem column_mem (w : (Fin r → D) → D) (column : Column D) :
    matrix column ∈ closure w := ⟨.var column,rfl⟩

theorem closure_closed (w : (Fin r → D) → D) : IsSubuniverse (powerOperation w) (closure w) := by
  classical
  intro a ha
  choose terms hterms using ha
  exact ⟨.node terms,congrArg (powerOperation w) (funext hterms)⟩

theorem closure_subdirect (w : (Fin r → D) → D) : IsSubdirectRelation (closure w) := by
  intro row d
  refine ⟨matrix (!row.1,some d),column_mem w _,?_⟩
  simp [matrix]

theorem closure_full [Fintype D] [Nontrivial D]
    {w : (Fin r → D) → D} (hw : IsSpecialWeakNearUnanimity w)
    (hpc : PolynomiallyComplete w) (hno : NoProperBinaryAbsorber w) (hnc : NoProperCenter w) :
    closure w = Set.univ := by
  classical
  have hR := closure_closed w
  have hsub := closure_subdirect w
  have hpair : ∀ i j : Row D, i ≠ j → binaryProjection (closure w) i j = Set.univ := by
    intro i j hij
    by_contra hproper
    obtain ⟨e,he⟩ := pc_pc_subdirect_graph_equiv_of_proper hw hw hpc hpc hno hno hnc hnc
      (binaryProjection_compatible (fun _ : Row D => w) hR i j)
      (hsub.binaryProjection i j) hproper
    have hcol (c : Column D) : e (matrix c i) = matrix c j :=
      (he _ _).mp ⟨matrix c,column_mem w c,rfl,rfl⟩
    rcases i with ⟨si,ai,bi⟩
    rcases j with ⟨sj,aj,bj⟩
    by_cases hs : si = sj
    · subst sj
      have hid (d : D) : e d = d := by simpa [matrix] using hcol (!si,some d)
      have ha : ai = aj := by simpa only [matrix,if_pos rfl,hid] using hcol (si,none)
      have hb : bi = bj := by simpa [matrix,hid] using hcol (!si,none)
      exact hij (Prod.ext rfl (Prod.ext ha hb))
    · obtain ⟨a,b,hab⟩ := exists_pair_ne D
      have ha : e ai = a := by simpa [matrix,hs] using hcol (si,some a)
      have hb : e ai = b := by simpa [matrix,hs] using hcol (si,some b)
      exact hab (ha.symm.trans hb)
  apply Set.eq_univ_of_forall
  intro a
  apply pc_subdirect_binary_decomposable (fun _ : Row D => w) (fun _ => hw)
    (fun _ => hno) (fun _ => hnc) (fun _ _ _ => Or.inl hpc)
    hR ⟨matrix (false,none),column_mem w _⟩ hsub a
  intro i j
  by_cases hij : i = j
  · subst j
    obtain ⟨row,hrow,hrowi⟩ := hsub i (a i)
    exact ⟨row,hrow,hrowi,hrowi⟩
  · exact (hpair i j hij).symm ▸ Set.mem_univ _

theorem exists_interpolating_term [Fintype D] [Nontrivial D]
    {w : (Fin r → D) → D} (hw : IsSpecialWeakNearUnanimity w)
    (hpc : PolynomiallyComplete w) (hno : NoProperBinaryAbsorber w) (hnc : NoProperCenter w) :
    ∃ term : AlgebraTerm r (Column D), ∀ side a b,
      term.eval w (fun column => matrix column (side,a,b)) = b := by
  have hmem : (fun row : Row D => row.2.2) ∈ closure w :=
    (closure_full hw hpc hno hnc).symm ▸ Set.mem_univ _
  obtain ⟨term,hterm⟩ := hmem
  refine ⟨term,?_⟩
  intro side a b
  simpa only [eval_powerOperation] using congrFun hterm (side,a,b)

end ImpDichotomy.CSP.AlgebraicReductions.PCFullFiber
