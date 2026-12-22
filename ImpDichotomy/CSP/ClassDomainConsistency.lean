import ImpDichotomy.CSP.MaximalClassReduction
import ImpDichotomy.CSP.FiniteLinkedComponentReductions

/-! # Literal one-consistency of the first class-reduction target intersection -/

namespace ImpDichotomy.CSP.Heterogeneous

open Algebra AlgebraicReductions ScopedInstance

variable {n r m : ℕ} {D : Type} [Fintype D] [DecidableEq D]
    {w : (Fin r → D) → D}

theorem System.classDomain_inter_oneConsistent
    (B T : ClosedDomains (X := Fin n) w)
    (P : System (Fin n) (fun x => (B.domains x : Set D)) m)
    (hT : B.subset T) (hone : P.IsOneConsistentOn (fun x => B.relative T x))
    (hP : P.PreservedBy (fun x => B.operation x)) (hr : 0 < r)
    (hcycle : P.IsPathCycleConsistent) (hw : IsIdempotent w)
    {x : Fin n} (c : OperationCongruence (B.operation x)) (a : (B.domains x : Set D)) :
    let E := P.activeCongruenceLinkedDomain c a
    let hE := P.activeCongruenceLinkedDomain_closed hP hr hcycle
      (fun y => restrictedOperation_idempotent (B.closed y) hw) c a
    let C := B.ofRelativeFamily E hE
    (P.toScoped.withDomains (T.intersect C).domains).IsOneConsistent := by
  dsimp only
  let E := P.activeCongruenceLinkedDomain c a
  let hE := P.activeCongruenceLinkedDomain_closed hP hr hcycle
    (fun y => restrictedOperation_idempotent (B.closed y) hw) c a
  let C := B.ofRelativeFamily E hE
  apply P.toScoped_withDomains_oneConsistent (T.intersect C).domains
    (fun y b hb => hT y (Finset.mem_inter.mp hb).1)
  intro j i b hb
  have hbE : b ∈ E ((P.constraint j).scope i) :=
    Eq.mp (congrArg (fun S : Set (B.domains ((P.constraint j).scope i) : Set D) => b ∈ S)
      (B.relative_ofRelativeFamily E hE _)) (Finset.mem_inter.mp hb).2
  obtain ⟨t,ht,hcoh,htD,hti⟩ := hone.inter_activeCongruenceLinkedDomain c a j i b
    ⟨(Finset.mem_inter.mp hb).1,hbE⟩
  refine ⟨t,ht,hcoh,fun q => Finset.mem_inter.mpr ⟨(htD q).1,?_⟩,hti⟩
  exact Eq.mp (congrArg (fun S : Set (B.domains ((P.constraint j).scope q) : Set D) => t q ∈ S)
    (B.relative_ofRelativeFamily E hE _).symm) (htD q).2

end ImpDichotomy.CSP.Heterogeneous
