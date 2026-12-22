import ImpDichotomy.CSP.RankedConcreteCoverAssembly
import ImpDichotomy.CSP.NativeCanonicalForkData

/-!
# The concrete source9.6 assembly on the actual native system

The original native relation rows are transported to canonical physical
coordinates through checked equivalences. The canonical expanded cover
is then composed with the actual native-to-canonical covering, producing
an actual normalized onto cover of the original native system. Its
cruciality and nonsubdirect linked connected selection are unchanged.
The remaining premises name only the literal local T2/T3 restricted-UNSAT
obligations in these concrete canonical-root cover states.
-/

namespace ImpDichotomy.CSP.Heterogeneous

open Algebra AlgebraicReductions ScopedInstance NamedCrucialCoverState

variable {D : Type} [Fintype D] [DecidableEq D] {n m r bound : ℕ}
  {w : (Fin r → D) → D} {B T : ClosedDomains (X := Fin n) w}
  {P : System (Fin n) (fun x => (B.domains x : Set D)) m}
  [∀ j,DecidableEq (P.constraint j).Index]

theorem exists_native_terminal_cover_of_ranked_concrete_unsat
    (hinj : ∀ j,Function.Injective (P.constraint j).scope)
    {kind : ReductionKind} (hmin : IsMinimalReductionOfType P.toScoped kind B T)
    (hproper : IsProperReduction P.toScoped B T)
    (hw : IsSpecialWeakNearUnanimity w) (hr : 2≤r)
    (hbound : DomainProfile.domainRank P.toScoped.vars B.domains≤bound)
    (hne : ∀ x,(T.domains x).Nonempty) (hone : P.IsOneConsistentOn (fun x => B.relative T x))
    (hcycle : P.IsPathCycleConsistent) (hirr : P.toScoped.IsIrreducible)
    (hcr : P.IsCrucial (fun x => B.operation x) (fun x => B.relative T x))
    (F : ForkData P (fun x => B.operation x)) (hnot : ¬F.IsConnected)
    (hIH : SmallerOneStepCriticalityIH w bound)
    (hsplit : ∀ S : NamedCrucialCoverState (P.toScoped.domainSystem B)
      (P.toScoped.domainOperations B) (fun x => B.relative T x.val),S.SplitUnsatisfiable)
    (hthird : ∀ S : NamedCrucialCoverState (P.toScoped.domainSystem B)
      (P.toScoped.domainOperations B) (fun x => B.relative T x.val),∀ hk hc,S.ThirdUnsatisfiable hk hc) :
    ∃ C : NormalizedExpandedCover P (fun x => B.operation x),
      Function.Surjective C.parent ∧
      C.system.IsCrucial (fun y => B.operation (C.parent y)) (fun y => B.relative T (C.parent y)) ∧
      Nonempty (NonSubdirectLinkedConnectedSelection C.system (fun y => B.operation (C.parent y))) := by
  classical
  have hBne (x : Fin n) : (B.domains x).Nonempty := by
    obtain ⟨a,ha⟩ := hne x
    exact ⟨a,hmin.1.1 x ha⟩
  letI (x : Fin n) : Nonempty (B.domains x : Set D) := ⟨⟨(hBne x).choose,(hBne x).choose_spec⟩⟩
  have hcanoncr := hcr.toScoped_domainSystem T hinj
  let G := F.toScoped_domainSystem hinj hcr hcycle
  have hcanonicalCover := System.direct_toScoped_domainSystem_cover B P
  have hnotG : ¬G.IsConnected := by
    intro hconnected
    have hzero := (hcanoncr.constraint (Classical.choice hcanoncr.nonempty)).unsatisfiable
    exact hnot (F.connected_of_unsatisfiable_expanded_cover hcr hcycle hinj G hcanonicalCover hzero hconnected)
  have hrawcycle := P.toScoped_cycleConsistent hcycle
  have hrawone := P.toScoped_withDomains_oneConsistent T.domains hmin.1.1 hone
  have hrawne : (P.toScoped.withDomains T.domains).NonemptyDomains := fun x _ => hne x
  obtain ⟨C,honto,hC,hselection⟩ := exists_terminal_cover_of_ranked_concrete_unsat hmin hproper rfl
    hw hr hbound hrawne hrawone hrawcycle hirr G hcanoncr hnotG hIH hsplit hthird
  let E : NormalizedExpandedCover P (fun x => B.operation x) := {
    Variables := C.Variables
    finite := C.finite
    decidableEq := C.decidableEq
    parent := fun y => (C.parent y).val
    count := C.count
    normalized := C.normalized
    covering := hcanonicalCover.trans C.covering
    compatible := C.compatible
  }
  refine ⟨E,?_,hC,hselection⟩
  intro x
  obtain ⟨y,hy⟩ := honto ⟨x,Finset.mem_univ _⟩
  exact ⟨y,congrArg Subtype.val hy⟩

end ImpDichotomy.CSP.Heterogeneous
