import ImpDichotomy.Algebra.HomogeneousWNUCenters
import ImpDichotomy.Algebra.PolymorphismClones

/-!
# Transitive symmetric actions force reflexive WNU relations to be full

Zhuk1501.04597 Lemma 6.2 in arity at least three, now proved without
Rosenberg's theorem. A maximal symmetric reflexive invariant of the actual
polymorphism clone has a center by the checked quotient/color argument.
The supplied transitive preserving permutations preserve this selected
relation and move its center to every carrier element, contradicting its
properness. Total symmetry of the original relation is not required.
-/

namespace ImpDichotomy.Algebra.OperationClone

variable {D : Type} {n r k : ℕ}

def HasTransitivePreservingPermutations (R : Set (Fin n → D)) : Prop :=
  ∀ a b : D, ∃ e : Equiv.Perm D, e a = b ∧
    ∀ row ∈ R, (fun i => e (row i)) ∈ R

theorem fullRowCenter_map_of_preserving_permutation
    {R : Set (Fin (r + 1) → D)} (e : Equiv.Perm D)
    (hpres : ∀ row ∈ R, (fun i => e (row i)) ∈ R)
    {a : D} (ha : a ∈ fullRowCenter R) : e a ∈ fullRowCenter R := by
  intro tail
  have hmem := hpres _ (ha (fun i => e.symm (tail i)))
  convert hmem using 1
  funext i
  refine Fin.cases ?_ (fun i => ?_) i
  · rfl
  · exact (e.apply_symm_apply (tail i)).symm

theorem reflexive_full_of_transitive_preserving_permutations [Fintype D]
    {w : (Fin k → D) → D} (hw : IsWeakNearUnanimity w) (hk : 2 ≤ k)
    {R : Set (Fin n → D)} (hn : 3 ≤ n)
    (hR : IsSubuniverse (powerOperation w) R) (hrefl : TotallyReflexive R)
    (htransitive : HasTransitivePreservingPermutations R) : R = Set.univ := by
  classical
  by_contra hproper
  let C := polymorphisms R
  let S := C.invariantClosure (repeatedTuples D n)
  have hSsubset : S ⊆ R := invariantClosure_le (polymorphisms_invariant R) hrefl
  have hSproper : S ≠ Set.univ := by
    intro hfull
    exact hproper (Set.Subset.antisymm (Set.subset_univ _) (hfull ▸ hSsubset))
  have hSrefl : TotallyReflexive S := C.invariantClosure_repeatedTuples_reflexive n
  have hSsym : TotallySymmetric S := C.invariantClosure_totallySymmetric (repeatedTuples_totallySymmetric D n)
  have hSinv : C.Invariant S := C.invariantClosure_invariant _
  obtain ⟨m, hm, T, hmax⟩ := C.exists_maximal_reflexive_invariant
    ⟨n, by omega, S, hSinv, hSrefl, hSsym, hSproper⟩
  have hm3 : 3 ≤ m := by
    by_contra hsmall
    exact hSproper (hmax.maximal_arity n (by omega) S hSinv hSrefl hSsym)
  cases m with
  | zero => omega
  | succ m =>
    have hclosed : IsSubuniverse (powerOperation w) T := hmax.invariant k w hR
    obtain ⟨⟨a₀, ha₀⟩, hcenterproper⟩ := hmax.center_of_wnu hw hk hclosed hm3
    apply hcenterproper
    apply Set.Subset.antisymm (Set.subset_univ _)
    intro a _
    obtain ⟨e, he, hpres⟩ := htransitive a₀ a
    have hTpres : ∀ row ∈ T, (fun i => e (row i)) ∈ T := by
      intro row hrow
      exact hmax.invariant 1 (fun args : Fin 1 → D => e (args 0))
        (unary_mem_polymorphisms e hpres) (fun _ => row) (fun _ => hrow)
    have hout := fullRowCenter_map_of_preserving_permutation e hTpres ha₀
    exact he ▸ hout

end ImpDichotomy.Algebra.OperationClone
