import ImpDichotomy.CSP.FiniteLinkedComponentSolutions
import ImpDichotomy.CSP.CoordinateFamilyRestrictions
import ImpDichotomy.CSP.NativeScopedRestrictions
import ImpDichotomy.Algebra.RelativeSubalgebras

/-! # Closed component domains and literal nonlinear certificate transport

The finite component domains carry the actual original basic operation.
An onto homomorphism explicitly identifies their carrier with the nested
native component carrier. Common binary terms and centers therefore
transport to precisely the smaller finite-domain instance.
-/

namespace ImpDichotomy.CSP.Heterogeneous

open Algebra AlgebraicReductions ScopedInstance

variable {X D : Type} [Fintype X] [DecidableEq X] [Fintype D] [DecidableEq D]
    {r m : ℕ} {w : (Fin r → D) → D}

noncomputable def System.activeLinkedClosedDomains
    (B : ClosedDomains (X := X) w)
    (P : System X (fun x => (B.domains x : Set D)) m)
    (hP : P.PreservedBy (fun x => B.operation x)) (hr : 0 < r)
    (hcycle : P.IsPathCycleConsistent) (hw : IsIdempotent w)
    (x : X) (c : (B.domains x : Set D)) : ClosedDomains (X := X) w where
  domains := P.activeLinkedFiniteDomains x c
  closed := by
    intro y a ha
    let a' : Fin r → (B.domains y : Set D) :=
      fun i => ⟨a i, P.activeLinkedFiniteDomains_subset x c y (ha i)⟩
    have hC := P.activeLinkedDomain_closed hP hr hcycle
      (fun z => restrictedOperation_idempotent (B.closed z) hw) x c y
    exact (P.mem_activeLinkedFiniteDomains_iff x c y (B.operation y a')).mpr
      (hC a' (fun i => (P.mem_activeLinkedFiniteDomains_iff x c y (a' i)).mp (ha i)))

def System.activeLinkedCarrierHom
    (B : ClosedDomains (X := X) w)
    (P : System X (fun x => (B.domains x : Set D)) m)
    (hP : P.PreservedBy (fun x => B.operation x)) (hr : 0 < r)
    (hcycle : P.IsPathCycleConsistent) (hw : IsIdempotent w)
    (x : X) (c : (B.domains x : Set D)) (y : X) :
    OperationHom ((P.activeLinkedClosedDomains B hP hr hcycle hw x c).operation y)
      (restrictedOperation (P.activeLinkedDomain_closed hP hr hcycle
        (fun z => restrictedOperation_idempotent (B.closed z) hw) x c y)) where
  toFun a := ⟨⟨a.val, P.activeLinkedFiniteDomains_subset x c y a.property⟩,
    (P.mem_activeLinkedFiniteDomains_iff x c y _).mp a.property⟩
  map_operation := fun _ => Subtype.ext (Subtype.ext rfl)

theorem System.activeLinkedCarrierHom_surjective
    (B : ClosedDomains (X := X) w)
    (P : System X (fun x => (B.domains x : Set D)) m)
    (hP : P.PreservedBy (fun x => B.operation x)) (hr : 0 < r)
    (hcycle : P.IsPathCycleConsistent) (hw : IsIdempotent w)
    (x : X) (c : (B.domains x : Set D)) (y : X) :
    Function.Surjective (P.activeLinkedCarrierHom B hP hr hcycle hw x c y) := by
  intro a
  exact ⟨⟨a.val.val, (P.mem_activeLinkedFiniteDomains_iff x c y a.val).mpr a.property⟩,
    Subtype.ext (Subtype.ext rfl)⟩

theorem System.activeLinkedClosedDomains_nonlinear_family
    (B T : ClosedDomains (X := X) w)
    (P : System X (fun x => (B.domains x : Set D)) m)
    (hP : P.PreservedBy (fun x => B.operation x)) (hr : 2 ≤ r)
    (hcycle : P.IsPathCycleConsistent) (hw : IsSpecialWeakNearUnanimity w)
    (x : X) (c : (B.domains x : Set D))
    {kind : ReductionKind} (hkind : kind = .absorbing ∨ kind = .central)
    (hfamily : UniformStructuralFamily kind (fun y => B.operation y) (fun y => B.relative T y))
    (hne : ∀ y, (P.activeLinkedDomain x c y ∩ B.relative T y).Nonempty) :
    UniformStructuralFamily kind
      (fun y => (P.activeLinkedClosedDomains B hP (by omega) hcycle hw.1.1 x c).operation y)
      (fun y => (P.activeLinkedClosedDomains B hP (by omega) hcycle hw.1.1 x c).relative T y) := by
  let hC := P.activeLinkedDomain_closed hP (by omega) hcycle
    (fun z => restrictedOperation_idempotent (B.closed z) hw.1.1) x c
  have hrestricted : UniformStructuralFamily kind (fun y => restrictedOperation (hC y))
      (fun y => {a : P.activeLinkedDomain x c y | a.val ∈ B.relative T y}) := by
    rcases hkind with rfl | rfl
    · exact hfamily.restrict_absorbing hC
    · exact hfamily.restrict_central hC hne
  exact hrestricted.pullback
    (fun y => (P.activeLinkedClosedDomains B hP (by omega) hcycle hw.1.1 x c).operation y)
    (fun y => restrictedOperation (hC y))
    (fun y => restrictedOperation_isSpecialWeakNearUnanimity
      ((P.activeLinkedClosedDomains B hP (by omega) hcycle hw.1.1 x c).closed y) hw) hr
    (fun y => P.activeLinkedCarrierHom B hP (by omega) hcycle hw.1.1 x c y)
    (fun y => P.activeLinkedCarrierHom_surjective B hP (by omega) hcycle hw.1.1 x c y) _

end ImpDichotomy.CSP.Heterogeneous
