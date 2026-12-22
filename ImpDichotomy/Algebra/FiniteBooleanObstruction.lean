import ImpDichotomy.Algebra.SmallBooleanRelations

/-!
# A finite Boolean obstruction for every bounded relational signature

The construction uses the clone's actual binary operations as a subalgebra
of a finite power. A universal operation for one sufficiently large arity
and a reflecting position in its square give an onto two-valued coordinate.
All relations with at most the chosen tuple bound lift to actual invariant
relations of the original clone. No projection-algebra theorem is assumed.
-/

namespace ImpDichotomy.Algebra

variable {D : Type}

namespace OperationClone

def HasTaylorOperation (C : OperationClone D) : Prop :=
  ∃ n, 0 < n ∧ ∃ t : (Fin n → D) → D, t ∈ C.operations n ∧ IsTaylor t

theorem hasTaylorOperation_of_subsingleton [Subsingleton D] (C : OperationClone D) :
    C.HasTaylorOperation := by
  refine ⟨1, by omega, projectionOperation 0, C.projections 1 0,
    isIdempotent_projection 0, ?_⟩
  intro i
  exact ⟨fun _ => false, fun _ => true, rfl, rfl, fun _ _ => Subsingleton.elim _ _⟩

theorem nontrivial_of_not_hasTaylorOperation (C : OperationClone D)
    (hnot : ¬C.HasTaylorOperation) : Nontrivial D := by
  rcases subsingleton_or_nontrivial D with hsub | hnontriv
  · letI := hsub
    exact (hnot C.hasTaylorOperation_of_subsingleton).elim
  · exact hnontriv

end OperationClone

theorem idempotent_operation_arity_pos [Nontrivial D] {r : ℕ} {g : (Fin r → D) → D}
    (hid : IsIdempotent g) : 0 < r := by
  by_contra h
  have hr : r = 0 := by omega
  obtain ⟨x, y, hxy⟩ := exists_pair_ne D
  have hargs : (fun _ : Fin r => x) = (fun _ : Fin r => y) := by
    funext i
    have hi := i.isLt
    omega
  exact hxy ((hid x).symm.trans ((congrArg g hargs).trans (hid y)))

structure BoundedBooleanCoding [Fintype D] (C : OperationClone D) (K : ℕ) where
  arity : ℕ
  arity_pos : 0 < arity
  operation : (Fin arity → D) → D
  member : operation ∈ C.operations arity
  idempotent : IsIdempotent operation
  squarePosition : Fin (arity * arity)
  reflecting : ReflectsMinorPosition (blockComposite operation operation) squarePosition
  coding : BinaryMinorCoding C operation
  binaryBound : Fintype.card C.BinaryOperation ≤ K
  common : ∀ f ∈ C.operations K, OperationMinor f operation
  positive : ∀ r (g : (Fin r → D) → D), g ∈ C.operations r → 0 < r

namespace OperationClone

theorem exists_bounded_boolean_coding [Fintype D] (C : OperationClone D)
    (hid : ∀ r (g : (Fin r → D) → D), g ∈ C.operations r → IsIdempotent g)
    (hnot : ¬C.HasTaylorOperation) (bound : ℕ) :
    Nonempty (BoundedBooleanCoding C (Fintype.card C.BinaryOperation + bound + 2)) := by
  classical
  let K := Fintype.card C.BinaryOperation + bound + 2
  have hK : 2 ≤ K := by omega
  obtain ⟨n, hn, t, ht, htid, hcommon⟩ := C.exists_common_minor_arity (by omega : 0 < K) (hid K)
  have hs : blockComposite t t ∈ C.operations (n * n) := C.blockComposite_mem ht ht
  have hsnot : ¬IsTaylor (blockComposite t t) :=
    fun hsTaylor => hnot ⟨n * n, Nat.mul_pos hn hn, blockComposite t t, hs, hsTaylor⟩
  obtain ⟨q, hq⟩ := exists_reflecting_position (blockComposite_idempotent htid htid) hsnot
  let code := BinaryMinorCoding.ofMinors (C.binary_minor_of_common_arity hK hcommon)
  letI : Nontrivial D := C.nontrivial_of_not_hasTaylorOperation hnot
  exact ⟨⟨n, hn, t, ht, htid, q, hq, code, by omega, hcommon,
    fun r g hg => idempotent_operation_arity_pos (hid r g hg)⟩⟩

end OperationClone

namespace BoundedBooleanCoding

variable [Fintype D] {C : OperationClone D} {K a : ℕ}

def color (W : BoundedBooleanCoding C K) : C.BinaryOperation → Fin 2 :=
  W.coding.color (finProdFinEquiv.symm W.squarePosition).1

theorem color_surjective (W : BoundedBooleanCoding C K) : Function.Surjective W.color :=
  W.coding.color_surjective W.idempotent W.reflecting

def flatten (args : Fin a → C.BinaryOperation) : (Fin a × (Fin 2 → D)) → D :=
  fun p => (args p.1).val p.2

def liftedRelation (W : BoundedBooleanCoding C K) (R : Finset (Fin a → Fin 2)) :
    Set ((Fin a × (Fin 2 → D)) → D) :=
  flatten '' W.coding.liftedRelation (finProdFinEquiv.symm W.squarePosition).1 R

theorem liftedRelation_invariant (W : BoundedBooleanCoding C K)
    (R : Finset (Fin a → Fin 2)) (hcard : R.card ≤ K) : C.Invariant (W.liftedRelation R) := by
  classical
  intro r g hg rows hrows
  choose args hargs heq using hrows
  let output : Fin a → C.BinaryOperation := fun j => C.binaryAction g hg (fun i => args i j)
  have hout := W.coding.liftedRelation_closed W.idempotent W.member W.reflecting W.binaryBound
    W.common g hg (W.positive r g hg) R hcard args hargs
  refine ⟨output, hout, ?_⟩
  funext p
  change g (fun i => (args i p.1).val p.2) = g (fun i => rows i p)
  exact congrArg g (funext (fun i => congrFun (heq i) p))

end BoundedBooleanCoding

end ImpDichotomy.Algebra
