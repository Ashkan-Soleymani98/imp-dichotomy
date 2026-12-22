import ImpDichotomy.Algebra.CyclicWindowGraph

/-!
# From window loops to the next absorbing power

The closing step of BK Section 4: a loop in a minimal absorber of `Rₙ`
projects to a minimal absorber of the original algebra and supplies a
constant tuple in `Rₙ₊₁`.
-/

namespace ImpDichotomy.CyclicWindowLoops

open Algebra CyclicCriterion CyclicLifting CyclicProjections CyclicProperFork CyclicWindowGraph

variable {D : Type} {k p : ℕ}

def prefixCoordinateHom {t : (Fin k → D) → D} {R : Set (ZMod p → D)}
    (hclosed : ClosedUnder t R) (n : ℕ) (i : Fin n) :
    OperationHom (restrictedOperation (prefixSet_isSubuniverse hclosed n)) t :=
  ⟨fun a => a.val i, fun _ => rfl⟩

theorem prefixCoordinateHom_image_univ {t : (Fin k → D) → D} {R : Set (ZMod p → D)}
    (hclosed : ClosedUnder t R) (n : ℕ) (i : Fin n)
    (hfull : coordinateProjection R (i.val : ZMod p) = Set.univ) :
    prefixCoordinateHom hclosed n i '' Set.univ = Set.univ := by
  apply Set.Subset.antisymm (Set.subset_univ _)
  intro b hb
  have hproj : b ∈ coordinateProjection R (i.val : ZMod p) := hfull.symm ▸ Set.mem_univ b
  obtain ⟨a, ha, hai⟩ := hproj
  exact ⟨⟨prefixTuple n a, a, ha, rfl⟩, Set.mem_univ _, hai⟩

theorem constant_prefix_of_window_loop {R : Set (ZMod p → D)} (n : ℕ)
    (v : prefixSet R (n + 1)) (hloop : (v, v) ∈ windowGraph R (n + 1)) :
    ∃ b : D, v.val = (fun _ => b) ∧ (fun _ : Fin (n + 2) => b) ∈ prefixSet R (n + 2) := by
  obtain ⟨a, ha, hav, hnext⟩ := hloop
  have hadj (i : Fin (n + 1)) : a ((i.val : ZMod p) + 1) = a (i.val : ZMod p) :=
    (congrFun hnext i).trans (congrFun hav i).symm
  have hnat (q : ℕ) (hq : q ≤ n + 1) : a (q : ZMod p) = a 0 := by
    induction q with
    | zero => simp only [Nat.cast_zero]
    | succ q ih =>
      have hq' : q < n + 1 := by omega
      have hs := hadj ⟨q, hq'⟩
      simpa only [Nat.cast_add, Nat.cast_one] using hs.trans (ih (by omega))
  refine ⟨a 0, ?_, a, ha, ?_⟩
  · funext i
    exact (congrFun hav i).symm.trans (hnat i.val (by omega))
  · funext i
    exact hnat i.val (by omega)

theorem exists_minimal_power_of_window_loop
    {t : (Fin k → D) → D} {R : Set (ZMod p → D)} (hclosed : ClosedUnder t R)
    (hfull : coordinateProjection R 0 = Set.univ) (n : ℕ)
    (hP2 : MinimalProductProperty t R (n + 2))
    {J : Set (prefixSet R (n + 1))}
    (hJ : IsMinimalAbsorbing (restrictedOperation (prefixSet_isSubuniverse hclosed (n + 1)))
      Set.univ J)
    {v : prefixSet R (n + 1)} (hv : v ∈ J) (hloop : (v, v) ∈ windowGraph R (n + 1)) :
    ∃ I : Set D, IsMinimalAbsorbing t Set.univ I ∧
      IsMinimalAbsorbing (powerOperation t) (prefixSet R (n + 2)) (powerSubset I (Fin (n + 2))) := by
  let f := prefixCoordinateHom hclosed (n + 1) 0
  let I : Set D := f '' J
  have hI : IsMinimalAbsorbing t Set.univ I := by
    have h := f.minimalAbsorbing_image hJ
    have hfull' : coordinateProjection R (((0 : Fin (n + 1)).val : ℕ) : ZMod p) = Set.univ := by
      simpa only [Fin.val_zero, Nat.cast_zero] using hfull
    rwa [prefixCoordinateHom_image_univ hclosed (n + 1) 0 hfull'] at h
  obtain ⟨b, hvb, hbprefix⟩ := constant_prefix_of_window_loop n v hloop
  have hbI : b ∈ I := by
    refine ⟨v, hv, ?_⟩
    exact congrFun hvb 0
  exact ⟨I, hI, hP2 (fun _ => I) (fun _ => hI)
    ⟨fun _ => b, hbprefix, fun _ => hbI⟩⟩

end ImpDichotomy.CyclicWindowLoops
