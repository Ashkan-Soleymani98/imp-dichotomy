import ImpDichotomy.Algebra.BinaryMinorFactor

/-!
# Boolean relations with boundedly many tuples survive the induced operations

For a nonempty input family, a relation with at most `K` tuples lets the
input rows be collapsed into `K` slots. The corresponding clone operation
is a minor of the universal operation, so the induced output is one of
the actual relation tuples. Empty relations are handled by the same
argument, since a positive-length input family cannot lie in them.
-/

namespace ImpDichotomy.Algebra.BinaryMinorCoding

variable {D : Type} {C : OperationClone D} {n r K a : ℕ} {t : (Fin n → D) → D}

theorem induced_preserves_small_relation (code : BinaryMinorCoding C t) (hid : IsIdempotent t)
    (ht : t ∈ C.operations n) {q : Fin (n * n)}
    (hq : ReflectsMinorPosition (blockComposite t t) q)
    (hcommon : ∀ f ∈ C.operations K, OperationMinor f t)
    (g : (Fin r → D) → D) (hg : g ∈ C.operations r) (hr : 0 < r)
    (R : Finset (Fin a → Fin 2)) (hcard : R.card ≤ K) :
    IsSubuniverse (powerOperation (code.induced (finProdFinEquiv.symm q).1 g hg)) (R : Set (Fin a → Fin 2)) := by
  classical
  intro rows hrows
  let default : R := ⟨rows ⟨0, hr⟩, hrows ⟨0, hr⟩⟩
  let m := Fintype.card R
  let enum : R ≃ Fin m := Fintype.equivFin R
  have hm : m ≤ K := by simpa only [m, Fintype.card_coe] using hcard
  let index : Fin r → Fin K := fun i => ⟨(enum ⟨rows i, hrows i⟩).val,
    (enum ⟨rows i, hrows i⟩).isLt.trans_le hm⟩
  let source : Fin K → R := fun i => if h : i.val < m then enum.symm ⟨i.val, h⟩ else default
  have hsource (j : Fin r) : source (index j) = ⟨rows j, hrows j⟩ := by
    change (if h : (enum ⟨rows j, hrows j⟩).val < m then
      enum.symm ⟨(enum ⟨rows j, hrows j⟩).val, h⟩ else default) = ⟨rows j, hrows j⟩
    rw [dif_pos (enum ⟨rows j, hrows j⟩).isLt]
    exact enum.symm_apply_apply _
  let f : (Fin K → D) → D := fun values => g (values ∘ index)
  have hf : f ∈ C.operations K := C.composition r K g (fun j values => values (index j)) hg
    (fun j => C.projections K (index j))
  obtain ⟨selected, hselected⟩ := code.induced_minor_projection hid ht hq f hf (hcommon f hf)
  have hcoordinate (j : Fin a) :
      code.induced (finProdFinEquiv.symm q).1 g hg (fun i => rows i j) =
        code.induced (finProdFinEquiv.symm q).1 f hf (fun i => (source i).val j) := by
    apply congrArg (code.color (finProdFinEquiv.symm q).1)
    apply Subtype.ext
    funext values
    apply congrArg g
    funext i
    change values (rows i j) = values ((source (index i)).val j)
    rw [hsource i]
  have hout : powerOperation (code.induced (finProdFinEquiv.symm q).1 g hg) rows =
      (source selected).val := by
    funext j
    exact (hcoordinate j).trans (hselected (fun i => (source i).val j))
  exact hout.symm ▸ (source selected).property

def liftedRelation (code : BinaryMinorCoding C t) (p : Fin n) (R : Finset (Fin a → Fin 2)) :
    Set (Fin a → C.BinaryOperation) := {args | (fun j => code.color p (args j)) ∈ R}

theorem liftedRelation_closed [Fintype D] (code : BinaryMinorCoding C t) (hid : IsIdempotent t)
    (ht : t ∈ C.operations n) {q : Fin (n * n)}
    (hq : ReflectsMinorPosition (blockComposite t t) q)
    (hK : Fintype.card C.BinaryOperation ≤ K)
    (hcommon : ∀ f ∈ C.operations K, OperationMinor f t)
    (g : (Fin r → D) → D) (hg : g ∈ C.operations r) (hr : 0 < r)
    (R : Finset (Fin a → Fin 2)) (hcard : R.card ≤ K) :
    IsSubuniverse (fun (rows : Fin r → Fin a → C.BinaryOperation) j => C.binaryAction g hg (fun i => rows i j))
      (code.liftedRelation (finProdFinEquiv.symm q).1 R) := by
  intro rows hrows
  have hout := code.induced_preserves_small_relation hid ht hq hcommon g hg hr R hcard
    (fun i j => code.color (finProdFinEquiv.symm q).1 (rows i j)) hrows
  change (fun j => code.color (finProdFinEquiv.symm q).1 (C.binaryAction g hg (fun i => rows i j))) ∈ R
  convert hout using 1
  funext j
  exact code.color_factors hid ht hq hK hcommon g hg (fun i => rows i j)

end ImpDichotomy.Algebra.BinaryMinorCoding
