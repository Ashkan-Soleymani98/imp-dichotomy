import ImpDichotomy.Algebra.TaylorReflectingPositions

/-!
# Actual binary operation coordinates from a reflecting square composite

Every binary clone operation is represented by a minor of one idempotent
operation. A reflecting position in its square composite gives a surjective
two-valued coordinate. That coordinate sends the original operation's
pointwise action to one fixed projection.
-/

namespace ImpDichotomy.Algebra

variable {D : Type} {n r : ℕ}

namespace OperationClone

abbrev BinaryOperation (C : OperationClone D) :=
  {f : (Fin 2 → D) → D // f ∈ C.operations 2}

noncomputable instance binaryOperationFintype [Fintype D] (C : OperationClone D) :
    Fintype C.BinaryOperation := Fintype.ofFinite _

def binaryProjection (C : OperationClone D) (i : Fin 2) : C.BinaryOperation :=
  ⟨projectionOperation i, C.projections 2 i⟩

def binaryAction (C : OperationClone D) (g : (Fin r → D) → D)
    (hg : g ∈ C.operations r) (args : Fin r → C.BinaryOperation) : C.BinaryOperation :=
  ⟨fun a => g (fun i => (args i).val a), C.composition r 2 g
    (fun i => (args i).val) hg (fun i => (args i).property)⟩

theorem binary_minor_of_common_arity (C : OperationClone D) {K : ℕ} (hK : 2 ≤ K)
    {t : (Fin n → D) → D} (hcommon : ∀ f ∈ C.operations K, OperationMinor f t)
    (f : C.BinaryOperation) : OperationMinor f.val t := by
  let index : Fin 2 → Fin K := fun i => ⟨i.val, i.isLt.trans_le hK⟩
  let g : (Fin K → D) → D := fun a => f.val (fun i => a (index i))
  have hg : g ∈ C.operations K := C.composition 2 K f.val
    (fun i a => a (index i)) f.property (fun i => C.projections K (index i))
  have hfg : OperationMinor f.val g := by
    refine ⟨fun i => if i.val = 1 then 1 else 0, ?_⟩
    intro a
    apply congrArg f.val
    funext i
    fin_cases i <;> rfl
  exact hfg.trans (hcommon g hg)

end OperationClone

structure BinaryMinorCoding (C : OperationClone D) (t : (Fin n → D) → D) where
  position : C.BinaryOperation → Fin n → Fin 2
  evaluate : ∀ f a, t (a ∘ position f) = f.val a

namespace BinaryMinorCoding

variable {C : OperationClone D} {t : (Fin n → D) → D}

noncomputable def ofMinors (hminor : ∀ f : C.BinaryOperation, OperationMinor f.val t) :
    BinaryMinorCoding C t where
  position f := Classical.choose (hminor f)
  evaluate f := Classical.choose_spec (hminor f)

def color (code : BinaryMinorCoding C t) (p : Fin n) (f : C.BinaryOperation) : Fin 2 :=
  code.position f p

private theorem first_evaluate (hid : IsIdempotent t) (a : Fin n → D) :
    blockComposite t t (fun i => a (finProdFinEquiv.symm i).1) = t a := by
  unfold blockComposite
  simp only [Equiv.symm_apply_apply]
  exact congrArg t (funext (fun i => hid (a i)))

theorem color_projection (code : BinaryMinorCoding C t) (hid : IsIdempotent t)
    {q : Fin (n * n)} (hq : ReflectsMinorPosition (blockComposite t t) q) (i : Fin 2) :
    code.color (finProdFinEquiv.symm q).1 (C.binaryProjection i) = i := by
  let f := C.binaryProjection i
  have hidentity (a : Fin 2 → D) :
      blockComposite t t (a ∘ (fun j => code.position f (finProdFinEquiv.symm j).1)) =
        blockComposite t t (a ∘ (fun _ => i)) := by
    calc
      _ = t (a ∘ code.position f) := first_evaluate hid _
      _ = a i := code.evaluate f a
      _ = blockComposite t t (fun _ => a i) := (blockComposite_idempotent hid hid (a i)).symm
  exact hq (Fin 2) _ _ hidentity

theorem color_surjective (code : BinaryMinorCoding C t) (hid : IsIdempotent t)
    {q : Fin (n * n)} (hq : ReflectsMinorPosition (blockComposite t t) q) :
    Function.Surjective (code.color (finProdFinEquiv.symm q).1) :=
  fun i => ⟨C.binaryProjection i, code.color_projection hid hq i⟩

theorem color_action (code : BinaryMinorCoding C t) (hid : IsIdempotent t)
    (ht : t ∈ C.operations n) {q : Fin (n * n)}
    (hq : ReflectsMinorPosition (blockComposite t t) q) (args : Fin n → C.BinaryOperation) :
    code.color (finProdFinEquiv.symm q).1 (C.binaryAction t ht args) =
      code.color (finProdFinEquiv.symm q).1 (args (finProdFinEquiv.symm q).1) := by
  let f := C.binaryAction t ht args
  let left : Fin (n * n) → Fin 2 := fun j => code.position f (finProdFinEquiv.symm j).1
  let right : Fin (n * n) → Fin 2 := fun j =>
    code.position (args (finProdFinEquiv.symm j).1) (finProdFinEquiv.symm j).2
  have hidentity (a : Fin 2 → D) : blockComposite t t (a ∘ left) = blockComposite t t (a ∘ right) := by
    calc
      _ = t (a ∘ code.position f) := first_evaluate hid _
      _ = f.val a := code.evaluate f a
      _ = blockComposite t t (a ∘ right) := by
        unfold blockComposite right
        simp only [Function.comp_apply, Equiv.symm_apply_apply]
        change t (fun i => (args i).val a) = t (fun i => t (a ∘ code.position (args i)))
        exact congrArg t (funext (fun i => (code.evaluate (args i) a).symm))
  have h := hq (Fin 2) left right hidentity
  change code.position f (finProdFinEquiv.symm q).1 =
    code.position (args (finProdFinEquiv.symm q).1) (finProdFinEquiv.symm q).2 at h
  rw [← reflecting_blockComposite_diagonal hid hq] at h
  exact h

end BinaryMinorCoding

end ImpDichotomy.Algebra
