import ImpDichotomy.Complexity.LinearQuotientAlgebra
import ImpDichotomy.Complexity.MachineLinearKernelRelations
import ImpDichotomy.CSP.ReductionStrategy

/-! # Actual quotient construction for literal current closed-domain algebras

The current domain algebra is exactly `B.operation x`, and the congruence
is exactly its `linearKernel`. Class codes preserve the quotient operation.
The complete varying instance is written by a genuine polynomial-time TM2
program; all fixed finite algebra data are part of that program.
-/

namespace ImpDichotomy.Complexity.LinearQuotientMachine

open Turing Computability Algebra CSP.AlgebraicReductions

variable {D : Type} [Fintype D] [DecidableEq D] {m n : ℕ}

theorem closedDomains_quotient_equiv (w : (Fin m → D) → D)
    (B : CSP.ScopedInstance.ClosedDomains (X := Fin n) w) (x : Fin n) :
    ∃e : Quotient (linearKernel (B.operation x)).setoid ≃ LinearKernelCodeMachine.quotientDomain w (B.domains x),
      (∀a : ↥(B.domains x : Set D),(e (Quotient.mk _ a)).val=LinearKernelCodeMachine.block w (B.domains x) a.val) ∧
      ∀a : Fin m → Quotient (linearKernel (B.operation x)).setoid,
        (e ((linearKernel (B.operation x)).quotientOperation a)).val=
          LinearKernelCodeMachine.operation w (B.domains x) (fun i => (e (a i)).val) :=
  LinearKernelCodeMachine.exists_quotient_operation_equiv w (B.domains x) (B.closed x)

theorem closedDomains_kernel_relation (w : (Fin m → D) → D)
    (B : CSP.ScopedInstance.ClosedDomains (X := Fin n) w) (x : Fin n)
    (a b : ↥(B.domains x : Set D)) :
    LinearKernelCodeMachine.related w (B.domains x,(a.val,b.val))=true ↔
      (linearKernel (B.operation x)).setoid.r a b :=
  LinearKernelCodeMachine.related_closed w (B.domains x) (B.closed x) a b

theorem closedDomains_classOperation_isLinear (w : (Fin m → D) → D) (hr : 2 ≤ m)
    (B : CSP.ScopedInstance.ClosedDomains (X := Fin n) w) (x : Fin n) (hne : (B.domains x).Nonempty) :
    IsLinear ((linearKernel (B.operation x)).classOperation (LinearKernelCodeMachine.embedding (B.domains x))) :=
  LinearKernelCodeMachine.classOperation_isLinear w hr (B.domains x) (B.closed x) hne

theorem quotient_closed_represents (w : (Fin m → D) → D) (P : CSP.ScopedInstance (Fin n) D)
    (B : CSP.ScopedInstance.ClosedDomains (X := Fin n) w)
    (raw : ScopedInstanceMachine.Data (D := D)) (hraw : ScopedInstanceMachine.Represents (P.withDomains B.domains) raw) :
    ScopedInstanceMachine.Represents (quotientInstance w (P.withDomains B.domains)) (quotient w raw) :=
  quotient_represents w (P.withDomains B.domains) raw hraw

theorem row_length (w : (Fin m → D) → D) (data : List D × Context (D := D)) :
    (row w data).length=data.1.length := by
  have h := RationalRowMachine.mapFrom_ofFn (entry w) data.2 0 data.1.length data.1.get
  rw [List.ofFn_get] at h
  rw [row,h,List.length_ofFn]

theorem constraint_rows_length_le (w : (Fin m → D) → D)
    (data : ScopedTableMachine.ConstraintData (D := D) × List (Finset D)) :
    (constraint w data).2.length≤data.1.2.length := by
  change (rows w data).length≤_
  rw [rows,List.length_map]
  exact List.length_filter_le _ _

theorem quotient_counts (w : (Fin m → D) → D) (raw : ScopedInstanceMachine.Data (D := D)) :
    (quotient w raw).1=raw.1 ∧ (quotient w raw).2.1.length=raw.2.1.length ∧
      (quotient w raw).2.2.length=raw.2.2.length :=
  ⟨rfl,List.length_map _,List.length_map _⟩

theorem polynomialTime (w : (Fin m → D) → D) :
    PolynomialTime (ScopedInstanceMachine.encoding (D := D)) (ScopedInstanceMachine.encoding (D := Finset D)) (quotient w) :=
  ⟨computableInPolyTime w⟩

end ImpDichotomy.Complexity.LinearQuotientMachine
