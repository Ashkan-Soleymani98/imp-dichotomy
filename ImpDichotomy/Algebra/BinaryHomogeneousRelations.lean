import ImpDichotomy.Algebra.IndistinguishablePairs

/-!
# Binary homogeneous relations are actual congruences

The h=2 branch after Pinsker math/0211420, Lemma 2.1.15. Reflexivity,
symmetry and homogeneity give an equivalence relation; preservation is
exactly congruence compatibility. A proper such relation is equality on a
simple algebra.
-/

namespace ImpDichotomy.Algebra.OperationClone

variable {D : Type} {k : ℕ}

def binaryHomogeneousCongruence {w : (Fin k → D) → D}
    {R : Set (Fin 2 → D)} (hR : IsSubuniverse (powerOperation w) R)
    (hrefl : TotallyReflexive R) (hsym : TotallySymmetric R)
    (hhomo : commonExtension R (Fin 2) = R) : OperationCongruence w := by
  classical
  refine {
    setoid := {
      r := fun a b => ![a, b] ∈ R
      iseqv := ⟨?_, ?_, ?_⟩
    }
    compatible := ?_
  }
  · intro a
    apply hrefl
    intro hinj
    have heq := hinj (a₁ := 0) (a₂ := 1) rfl
    exact (by decide : (0 : Fin 2) ≠ 1) heq
  · intro a b hab
    have hmem := hsym _ hab (Equiv.swap 0 1)
    convert hmem using 1
    funext q
    fin_cases q <;> simp
  · intro a b c hab hbc
    apply homogeneous_mem_of_replacements hrefl hsym hhomo (z := b)
    intro j
    fin_cases j
    · convert hbc using 1
      funext q
      fin_cases q <;> simp
    · convert hab using 1
      funext q
      fin_cases q <;> simp
  · intro a b hab
    have hmem := hR (fun i => ![a i, b i]) hab
    change ![w a, w b] ∈ R
    convert hmem using 1
    funext q
    fin_cases q <;> rfl

theorem binary_homogeneous_eq_equality {w : (Fin k → D) → D}
    (hsimple : IsSimple w) {R : Set (Fin 2 → D)}
    (hR : IsSubuniverse (powerOperation w) R)
    (hrefl : TotallyReflexive R) (hsym : TotallySymmetric R)
    (hhomo : commonExtension R (Fin 2) = R) (hproper : R ≠ Set.univ) :
    R = coordinateHyperplane 0 1 := by
  let c := binaryHomogeneousCongruence hR hrefl hsym hhomo
  rcases hsimple c with heq | hfull
  · ext row
    have hrow : ![row 0, row 1] = row := by funext q; fin_cases q <;> rfl
    simpa only [c, binaryHomogeneousCongruence, hrow, coordinateHyperplane, Set.mem_setOf_eq] using
      heq (row 0) (row 1)
  · exfalso
    apply hproper
    apply Set.Subset.antisymm (Set.subset_univ _)
    intro row _
    have hmem := hfull (row 0) (row 1)
    have hrow : ![row 0, row 1] = row := by funext q; fin_cases q <;> rfl
    exact hrow ▸ hmem

end ImpDichotomy.Algebra.OperationClone
