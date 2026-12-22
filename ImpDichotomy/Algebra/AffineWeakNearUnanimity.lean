import ImpDichotomy.Algebra.LinearPolynomial

/-!
# Special WNU operations preserving an abelian-group relation

Preservation of the additive parallelogram relation and idempotence make
an operation additive. Its coordinate endomorphisms are equal by WNU,
injective by idempotence, and idempotent by specialness. Therefore they
are identities and the operation is the sum of its inputs. This proves
the affine special-WNU calculation needed in Zhuk Theorem 5.1(4); it does
not assume that a general maximal clone has an affine representation.
-/

namespace ImpDichotomy.Algebra

variable {G : Type} [AddCommGroup G] {k : ℕ}

structure AdditiveOperationRepresentation (w : (Fin k → G) → G) where
  coefficient : Fin k → G →+ G
  eval_eq : ∀ a : Fin k → G, w a = ∑ i : Fin k, coefficient i (a i)

def coordinateSingleHom (i : Fin k) : G →+ (Fin k → G) where
  toFun := fun x j => if j = i then x else 0
  map_zero' := by funext j; by_cases hji : j = i <;> simp only [hji, if_true, if_false]; all_goals rfl
  map_add' := by
    intro x y
    funext j
    by_cases hji : j = i <;> simp only [hji, if_true, if_false, Pi.add_apply, add_zero]

def additiveRepresentation (h : (Fin k → G) →+ G) :
    AdditiveOperationRepresentation h where
  coefficient := fun i => h.comp (coordinateSingleHom i)
  eval_eq := by
    intro a
    have hargs : (∑ i : Fin k, coordinateSingleHom i (a i)) = a := by
      funext j
      simp only [Finset.sum_apply, coordinateSingleHom, AddMonoidHom.coe_mk,
        ZeroHom.coe_mk, Finset.sum_ite_eq, Finset.mem_univ, if_true]
    have hsum := map_sum h (fun i => coordinateSingleHom i (a i)) Finset.univ
    rw [hargs] at hsum
    exact hsum

theorem AdditiveOperationRepresentation.pointed_zero
    {w : (Fin k → G) → G} (h : AdditiveOperationRepresentation w) (i : Fin k) (y : G) :
    pointed w i 0 y = h.coefficient i y := by
  unfold pointed
  rw [h.eval_eq]
  have hargs : (fun j => h.coefficient j (oneException 0 y i j)) =
      fun j => if j = i then h.coefficient i y else 0 := by
    funext j
    by_cases hji : j = i
    · subst j
      simp only [oneException, if_true]
    · simp only [oneException, if_neg hji, map_zero]
  change (∑ j : Fin k, (fun j => h.coefficient j (oneException 0 y i j)) j) = _
  rw [hargs]
  simp only [Finset.sum_ite_eq', Finset.mem_univ, if_true]

theorem AdditiveOperationRepresentation.coefficient_eq
    {w : (Fin k → G) → G} (h : AdditiveOperationRepresentation w)
    (hw : IsWeakNearUnanimity w) (i j : Fin k) : h.coefficient i = h.coefficient j := by
  apply AddMonoidHom.ext
  intro y
  have heq := hw.2 0 y i j
  change pointed w i 0 y = pointed w j 0 y at heq
  simpa only [h.pointed_zero] using heq

theorem AdditiveOperationRepresentation.coefficient_injective
    {w : (Fin k → G) → G} (h : AdditiveOperationRepresentation w)
    (hw : IsWeakNearUnanimity w) (i : Fin k) : Function.Injective (h.coefficient i) := by
  intro x y hxy
  have hargs : (fun j => h.coefficient j x) = fun j => h.coefficient j y := by
    funext j
    rw [h.coefficient_eq hw j i, hxy]
  have heq : w (fun _ => x) = w (fun _ => y) := by
    rw [h.eval_eq, h.eval_eq]
    exact congrArg (fun a : Fin k → G => ∑ j, a j) hargs
  simpa only [hw.1 x, hw.1 y] using heq

theorem AdditiveOperationRepresentation.coefficient_apply_eq
    {w : (Fin k → G) → G} (h : AdditiveOperationRepresentation w)
    (hw : IsSpecialWeakNearUnanimity w) (i : Fin k) (y : G) : h.coefficient i y = y := by
  have heq := hw.2 i 0 y
  simp only [h.pointed_zero] at heq
  exact h.coefficient_injective hw.1 i heq

theorem AdditiveOperationRepresentation.eq_sum
    {w : (Fin k → G) → G} (h : AdditiveOperationRepresentation w)
    (hw : IsSpecialWeakNearUnanimity w) : w = sumOperation := by
  funext a
  rw [h.eval_eq]
  exact Finset.sum_congr rfl (fun i _ => h.coefficient_apply_eq hw i (a i))

def parallelogramRelation : Set (Fin 4 → G) := {a | a 0 + a 1 = a 2 + a 3}

theorem additive_of_parallelogram
    {w : (Fin k → G) → G} (hid : IsIdempotent w)
    (hR : IsSubuniverse (powerOperation w) (parallelogramRelation (G := G))) :
    ∀ a b : Fin k → G, w (fun i => a i + b i) = w a + w b := by
  intro a b
  let rows : Fin k → Fin 4 → G := fun i => ![a i, b i, a i + b i, 0]
  have hrows (i : Fin k) : rows i ∈ parallelogramRelation := by
    change a i + b i = (a i + b i) + 0
    exact (add_zero _).symm
  have hmem := hR rows hrows
  change w a + w b = w (fun i => a i + b i) + w (fun _ => 0) at hmem
  rw [hid 0, add_zero] at hmem
  exact hmem.symm

def parallelogramOperationHom
    {w : (Fin k → G) → G} (hid : IsIdempotent w)
    (hR : IsSubuniverse (powerOperation w) (parallelogramRelation (G := G))) :
    (Fin k → G) →+ G where
  toFun := w
  map_zero' := hid 0
  map_add' := additive_of_parallelogram hid hR

theorem special_wnu_eq_sum_of_parallelogram
    {w : (Fin k → G) → G} (hw : IsSpecialWeakNearUnanimity w)
    (hR : IsSubuniverse (powerOperation w) (parallelogramRelation (G := G))) :
    w = sumOperation := by
  exact (additiveRepresentation (parallelogramOperationHom hw.1.1 hR)).eq_sum hw

end ImpDichotomy.Algebra
