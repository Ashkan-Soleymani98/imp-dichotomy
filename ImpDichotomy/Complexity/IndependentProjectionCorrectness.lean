import ImpDichotomy.Complexity.MachineIndependentCoordinateLearning

/-! # Correctness of the actual zero-prefix test and learned projection row

The relation is the projection interpreted by the explicit pin-query
program. Fullness and the equation follow from finite sum closure and a
full independent-prefix projection. No equation or affine graph is input.
-/

namespace ImpDichotomy.Complexity.IndependentProjectionLearningMachine

open Algebra CSP AffineLearning

variable {K C : Type} {p h r : ℕ} [Fact p.Prime]

theorem zeroFiberFull_iff_full (alphabet : List (ZMod p)) (complete : ∀z,z∈alphabet)
    (solve : Solve (K := K) (F := ZMod p) (C := C)) (names : Fin (h+1)→K) (context : C)
    (R : Set ((Fin h→ZMod p)×ZMod p))
    (hr : 2 ≤ r) (hR : IsSubuniverse (sumOperation (G := (Fin h→ZMod p)×ZMod p) (k := r)) R)
    (hproj : PrimeAffine.FullFirstProjection R)
    (hquery : ∀values : Fin (h+1)→ZMod p,
      solve (List.ofFn (fun j=>(names j,values j)),context)=true ↔ (Fin.tail values,values 0)∈R) :
    zeroFiberFull alphabet solve (List.ofFn names,context)=true ↔ R=Set.univ := by
  rw [zeroFiberFull_ofFn]
  have htest (z : ZMod p) :
      solve (List.ofFn (fun j=>(names j,(Fin.cons z (0 : Fin h→ZMod p) : Fin (h+1)→ZMod p) j)),context)=true ↔
        (0,z)∈R := by
    simpa only [Fin.tail_cons,Fin.cons_zero] using hquery (Fin.cons z 0)
  constructor
  · intro hall
    have hmem (z : ZMod p) : (0,z)∈R := (htest z).mp ((List.all_eq_true.mp hall) z (complete z))
    by_contra hproper
    obtain ⟨f,b,hgraph⟩ := PrimeAffine.exists_affine_graph_of_finite_sumClosed hr hR hproj hproper
    have hz := (hgraph 0 0).mp (hmem 0)
    have ho := (hgraph 0 1).mp (hmem 1)
    exact zero_ne_one (hz.trans ho.symm)
  · intro hfull
    apply List.all_eq_true.mpr
    intro z _
    apply (htest z).mpr
    rw [hfull]
    trivial

theorem learned_projection_correct (alphabet : List (ZMod p)) (complete : ∀z,z∈alphabet)
    (solve : Solve (K := K) (F := ZMod p) (C := C)) (names : Fin (h+1)→K) (context : C)
    (R : Set ((Fin h→ZMod p)×ZMod p))
    (hr : 2 ≤ r) (hR : IsSubuniverse (sumOperation (G := (Fin h→ZMod p)×ZMod p) (k := r)) R)
    (hproj : PrimeAffine.FullFirstProjection R)
    (hquery : ∀values : Fin (h+1)→ZMod p,
      solve (List.ofFn (fun j=>(names j,values j)),context)=true ↔ (Fin.tail values,values 0)∈R)
    (u : Fin h→ZMod p) (z : ZMod p) :
    (AnchoredAffineLearningMachine.decodeEquation (h+1)
      (learned alphabet solve (List.ofFn names,context))).Holds (Fin.cons z u) ↔ (u,z)∈R := by
  rw [learned_ofFn]
  exact PrimeAffine.learn_full_prime_projection_correct hr hR hproj alphabet complete _ hquery u z

end ImpDichotomy.Complexity.IndependentProjectionLearningMachine
