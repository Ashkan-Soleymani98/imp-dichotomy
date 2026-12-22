import ImpDichotomy.CSP.CrucialInstances
import ImpDichotomy.CSP.LinearCoordinateProjections
import ImpDichotomy.CSP.NativeDomainRestrictions
import ImpDichotomy.CSP.CoordinateLinkedPaths

/-! # A crucial linear restriction with several constraints is one-consistent

Weakening a different actual constraint supplies a smaller-domain row of
the selected one. Source 8.5 then makes its minimal linear restriction
subdirect. The proof retains literal rows and scope coherence.
-/

namespace ImpDichotomy.CSP.Heterogeneous

open Algebra AlgebraicReductions Relations

variable {X : Type} {A : X→Type} [∀ x,Finite (A x)] {m k : ℕ}
    {P : System X A m} [∀ j,DecidableEq (P.constraint j).Index]
    {w : ∀ x,(Fin k→A x)→A x}

theorem System.IsCrucial.linear_oneConsistent_of_multiple
    {D : ∀ x,Set (A x)} (hcr : P.IsCrucial w D) (hm : 2 ≤ m) (hk : 2 ≤ k)
    (hmin : ∀ x,IsMinimalNonemptySubuniverseOf (IsLinearSubuniverse (w x)) (D x))
    (hno : ∀ x,NoProperBinaryAbsorber (w x))
    (hP : P.PreservedBy w) (hinj : ∀ j,Function.Injective (P.constraint j).scope)
    (hsub : ∀ j,IsSubdirectRelation (P.constraint j).relation) :
    P.IsOneConsistentOn D := by
  classical
  intro j i a ha
  letI : Fintype (P.constraint j).Index := (P.constraint j).enumeration
  letI (q : (P.constraint j).Index) : Fintype (A ((P.constraint j).scope q)) := Fintype.ofFinite _
  obtain ⟨s,_,hs⟩ := Finset.exists_mem_ne (s := Finset.univ)
    (by simpa only [Finset.card_univ,Fintype.card_fin] using (show 1 < m by omega)) j
  obtain ⟨φ,hφ,hφD⟩ := (hcr.constraint s).weakened_solution
  have hrow : ∃ row∈(P.constraint j).relation,∀ q,row q∈D ((P.constraint j).scope q) :=
    ⟨fun q => φ ((P.constraint j).scope q),hφ.1 j hs.symm,fun q => hφD _⟩
  have himage := minimal_linear_restrictedCoordinateImage
    (fun q => w ((P.constraint j).scope q)) hk (hP j)
    (fun q => D ((P.constraint j).scope q)) (fun q => (hmin _).2.1)
    hrow i (hsub j i) (hno _) (hmin _)
  have haImage : a∈restrictedCoordinateImage (P.constraint j).relation
      (fun q => D ((P.constraint j).scope q)) i := himage.symm ▸ ha
  obtain ⟨row,hrow,hrowD,hroot⟩ := haImage
  exact ⟨row,hrow,(P.constraint j).coherentTuple_of_scope_injective (hinj j) row,hrowD,hroot⟩

end ImpDichotomy.CSP.Heterogeneous
