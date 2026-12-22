import ImpDichotomy.CSP.NonlinkedCoordinateQueries
import ImpDichotomy.CSP.LinearKernel

/-!
# CheckTuple for the actual least linear quotients

The quotient congruences and their prime-product charts are obtained from
the existing finite-algebra theorem. There is no supplied quotient
correctness or coordinate-membership oracle. The only recursive solver
contract concerns strictly smaller maximum domains.

Quotient representatives, chart choice and coordinate numbering are
noncomputable here; this is a mathematical algorithm interface.
-/

namespace ImpDichotomy.CSP.HeterogeneousAffine.LinearKernelCoordinates

open Algebra Relations ScopedInstance Heterogeneous AlgebraicReductions

variable {D : Type} [Fintype D] [DecidableEq D] {n m r : ℕ} {w : (Fin r→D)→D}
    (B : ClosedDomains (X := Fin n) w)

abbrev Carrier (x : Fin n) := Quotient (linearKernel (B.operation x)).setoid

noncomputable def operation (x : Fin n) : (Fin r→Carrier B x)→Carrier B x :=
  (linearKernel (B.operation x)).quotientOperation

noncomputable def quotient (x : Fin n) : OperationHom (B.operation x) (operation B x) :=
  (linearKernel (B.operation x)).quotientHom

omit [Fintype D] [DecidableEq D] in
theorem quotient_surjective (x : Fin n) : Function.Surjective (quotient B x) :=
  (linearKernel (B.operation x)).quotientHom_surjective

noncomputable def witness (hne : ∀ x,(B.domains x).Nonempty) (hr : 2≤r)
    (x : Fin n) : LinearWitness (operation B x) := by
  letI : Nonempty (B.domains x : Set D) := ⟨⟨(hne x).choose,(hne x).choose_spec⟩⟩
  exact Classical.choice (linearKernel_quotient_isLinear (w := B.operation x) hr).2

variable (P : System (Fin n) (fun x => (B.domains x : Set D)) m)

theorem exists_correct_actual_kernel_checkTuple
    (hne : ∀ x,(B.domains x).Nonempty) (hr : 2≤r)
    (hP : P.PreservedBy (fun x => B.operation x))
    (hcycle : P.IsPathCycleConsistent) (hw : IsIdempotent w)
    (hnf : ¬P.toScoped.IsFragmented) (hnl : ¬P.IsLinked)
    (solve : ScopedInstance (Fin n) D→Bool)
    (hIH : ∀ R : ScopedInstance (Fin n) D,R.maxDomainSize<P.toScoped.maxDomainSize →
      (∀ y,IsSubuniverse w (R.domains y : Set D)) →
      (∀ C∈R.constraints,IsSubuniverse (powerOperation w) (C.table : Set (C.scope→D))) →
      (solve R=true ↔ R.Solutions.Nonempty)) :
    ∃ root,P.Occurs root ∧
      (∀ (selected : Finset (Fin (Fintype.card (Coordinate (witness B hne hr)))))
        (t : ∀ j,ZMod (prime (witness B hne hr) j)),
        CoordinatePins.checkTuple B P (witness B hne hr) (quotient B) root solve selected t=true ↔
          ∃ a∈P.Solutions,∀ j∈selected,
            flatten (witness B hne hr) (fun x => quotient B x (a x)) j=t j) ∧
      (∀ selected t,∀ c : (B.domains root : Set D),
        (P.pinnedNonlinkedInput
          (CoordinatePins.domains B (witness B hne hr) (quotient B) selected t) root c).maxDomainSize<
          P.toScoped.maxDomainSize) := by
  exact CoordinatePins.exists_correct_checkTuple_root B P (witness B hne hr) (quotient B)
    hP (by omega) hcycle hw hnf hnl (quotient_surjective B) solve hIH

end ImpDichotomy.CSP.HeterogeneousAffine.LinearKernelCoordinates
