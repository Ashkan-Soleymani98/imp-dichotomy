import ImpDichotomy.Algebra.BinaryMinorCoding

/-!
# The two-valued coordinate factors arbitrary clone operations

Every fixed-arity minor of the universal operation acts as one projection
on the two-valued coordinate. An arbitrary operation's binary inputs can
be enumerated inside that fixed arity. Comparing this enumeration with
the canonical binary projections proves that its output coordinate
depends only on the input coordinates.
-/

namespace ImpDichotomy.Algebra.BinaryMinorCoding

open OperationClone

variable {D : Type} {C : OperationClone D} {n r K : ℕ} {t : (Fin n → D) → D}

theorem color_minor_action (code : BinaryMinorCoding C t) (hid : IsIdempotent t)
    (ht : t ∈ C.operations n) {q : Fin (n * n)}
    (hq : ReflectsMinorPosition (blockComposite t t) q)
    (g : (Fin r → D) → D) (hg : g ∈ C.operations r) (hminor : OperationMinor g t) :
    ∃ i : Fin r, ∀ args : Fin r → C.BinaryOperation,
      code.color (finProdFinEquiv.symm q).1 (C.binaryAction g hg args) =
        code.color (finProdFinEquiv.symm q).1 (args i) := by
  obtain ⟨position, hposition⟩ := hminor
  refine ⟨position (finProdFinEquiv.symm q).1, ?_⟩
  intro args
  have haction : C.binaryAction g hg args = C.binaryAction t ht (args ∘ position) := by
    apply Subtype.ext
    funext a
    exact (hposition (fun i => (args i).val a)).symm
  rw [haction, code.color_action hid ht hq]
  rfl

def induced (code : BinaryMinorCoding C t) (p : Fin n)
    (g : (Fin r → D) → D) (hg : g ∈ C.operations r) (values : Fin r → Fin 2) : Fin 2 :=
  code.color p (C.binaryAction g hg (fun i => C.binaryProjection (values i)))

theorem induced_minor_projection (code : BinaryMinorCoding C t) (hid : IsIdempotent t)
    (ht : t ∈ C.operations n) {q : Fin (n * n)}
    (hq : ReflectsMinorPosition (blockComposite t t) q)
    (g : (Fin r → D) → D) (hg : g ∈ C.operations r) (hminor : OperationMinor g t) :
    ∃ i : Fin r, ∀ values : Fin r → Fin 2, code.induced (finProdFinEquiv.symm q).1 g hg values = values i := by
  obtain ⟨i, hi⟩ := code.color_minor_action hid ht hq g hg hminor
  refine ⟨i, ?_⟩
  intro values
  exact (hi (fun j => C.binaryProjection (values j))).trans (code.color_projection hid hq (values i))

theorem color_factors [Fintype D] (code : BinaryMinorCoding C t) (hid : IsIdempotent t)
    (ht : t ∈ C.operations n) {q : Fin (n * n)}
    (hq : ReflectsMinorPosition (blockComposite t t) q)
    (hK : Fintype.card C.BinaryOperation ≤ K)
    (hcommon : ∀ f ∈ C.operations K, OperationMinor f t)
    (g : (Fin r → D) → D) (hg : g ∈ C.operations r) (args : Fin r → C.BinaryOperation) :
    code.color (finProdFinEquiv.symm q).1 (C.binaryAction g hg args) =
      code.induced (finProdFinEquiv.symm q).1 g hg
        (fun i => code.color (finProdFinEquiv.symm q).1 (args i)) := by
  classical
  let F := C.BinaryOperation
  let enum : F ≃ Fin (Fintype.card F) := Fintype.equivFin F
  let index : Fin r → Fin K := fun j => ⟨(enum (args j)).val, (enum (args j)).isLt.trans_le hK⟩
  let source : Fin K → F := fun i => if h : i.val < Fintype.card F then enum.symm ⟨i.val, h⟩
    else C.binaryProjection 0
  have hsource (j : Fin r) : source (index j) = args j := by
    change (if h : (enum (args j)).val < Fintype.card F then enum.symm ⟨(enum (args j)).val, h⟩
      else C.binaryProjection 0) = args j
    rw [dif_pos (enum (args j)).isLt]
    exact enum.symm_apply_apply (args j)
  let f : (Fin K → D) → D := fun a => g (a ∘ index)
  have hf : f ∈ C.operations K := C.composition r K g (fun j a => a (index j)) hg
    (fun j => C.projections K (index j))
  obtain ⟨selected, hselected⟩ := code.color_minor_action hid ht hq f hf (hcommon f hf)
  let canonical : Fin K → F := fun i => C.binaryProjection (code.color (finProdFinEquiv.symm q).1 (source i))
  have hargs : C.binaryAction f hf source = C.binaryAction g hg args := by
    apply Subtype.ext
    funext a
    apply congrArg g
    funext j
    exact congrArg (fun operation : F => operation.val a) (hsource j)
  have hcanonical : C.binaryAction f hf canonical =
      C.binaryAction g hg (fun j => C.binaryProjection (code.color (finProdFinEquiv.symm q).1 (args j))) := by
    apply Subtype.ext
    funext a
    apply congrArg g
    funext j
    change a (code.color (finProdFinEquiv.symm q).1 (source (index j))) =
      a (code.color (finProdFinEquiv.symm q).1 (args j))
    rw [hsource]
  calc
    _ = code.color (finProdFinEquiv.symm q).1 (source selected) := by
      rw [← hargs]
      exact hselected source
    _ = code.color (finProdFinEquiv.symm q).1 (canonical selected) :=
      (code.color_projection hid hq _).symm
    _ = code.color (finProdFinEquiv.symm q).1 (C.binaryAction f hf canonical) := (hselected canonical).symm
    _ = _ := congrArg (code.color (finProdFinEquiv.symm q).1) hcanonical

end ImpDichotomy.Algebra.BinaryMinorCoding
