import ImpDichotomy.CSP.FiniteKeyPCExclusion
import ImpDichotomy.CSP.PCIrreducibleFibers

/-!
# Actual PC repairs of specified covered key tuples

The actual fork quotient has unique completion and a specified essential
key tuple, so its selected coordinate is not PC by the original-block
argument. The literal finite PC-presentation image then provides an
original reduced value in the required fork class. The exact old tuple
and the chosen stable-cover pair are retained.
-/

namespace ImpDichotomy.CSP.Relations

open Algebra AlgebraicReductions CoordinateBlocks

theorem finite_key_fixed_repair_of_pc
    {I : Type} [Fintype I] [DecidableEq I] {A : I → Type} [∀ i,Finite (A i)]
    {k : ℕ} (w : ∀ i,(Fin k → A i) → A i) {R : Set (∀ i,A i)}
    (hw : ∀ i,IsSpecialWeakNearUnanimity (w i)) (hk : 3 ≤ k) (hn : 3 ≤ Fintype.card I)
    (hR : IsSubuniverse (productOperation w) R) (hsub : IsSubdirectRelation R)
    (hrect : IsRectangular R) (hno : NoDummy R)
    (a : ∀ i,A i) (hkey : IsKeyTuple R a) (i : I)
    (hc : IsIrreducibleCongruence (coordinateCongruence w hR hsub i (hrect i)))
    (hnoB : NoProperBinaryAbsorber (w i)) (hnc : NoProperCenter (w i))
    {D : Set (A i)} (haD : a i∈D) (hD : IsPCSubuniverse (w i) D)
    (hcoord : a∈coordinateExtension R i (chosenStableCover hc)) :
    ∃ b∈D,b∈coordinateFiber R a i ∧ (a i,b)∈chosenStableCover hc := by
  classical
  let v := CoordinateForkQuotients.operation w hR hsub hrect
  let Q := CoordinateForkQuotients.relation w hR hsub hrect
  have hnotpc : ¬PolynomiallyComplete (v i) :=
    finite_original_key_coordinate_not_polynomiallyComplete v
      (CoordinateForkQuotients.operation_special_wnu w hR hsub hrect hw) hk hn
      (CoordinateForkQuotients.relation_closed w hR hsub hrect)
      (CoordinateForkQuotients.relation_subdirect w hR hsub hrect)
      (CoordinateForkQuotients.keyTuple_mapTuple w hR hsub hrect hkey)
      (CoordinateForkQuotients.essentialTuple_mapTuple w hR hsub hrect (hkey.isEssentialTuple hno))
      (fun j u hu z hz hrest => CoordinateForkQuotients.relation_unique_completion w hR hsub hrect j hu hz hrest) i
  obtain ⟨base,hbase,hpair⟩ := hcoord
  obtain ⟨b,hb,hclass⟩ := chosenStableCover_fiber_meets_pc (hw i) hnoB hnc
    (coordinateCongruence w hR hsub i (hrect i)) hc hnotpc hD (a i) base haD hpair
  have hrow := hrect i (Function.update a i base) hbase b (by
    simpa only [Function.update_self] using hclass)
  have hrepair : b∈coordinateFiber R a i := by
    simpa only [coordinateFiber,Function.update_idem] using hrow
  exact ⟨b,hb,hrepair,coordinateFiber_cover_pair a i (chosenStableCover_stable hc)
    hbase hpair hrepair⟩

end ImpDichotomy.CSP.Relations
