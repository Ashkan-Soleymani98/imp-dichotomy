import ImpDichotomy.Algebra.SpecialWeakNearUnanimity
import ImpDichotomy.Algebra.Congruences

/-!
# WNU identities under algebraic constructions

Homomorphisms preserve pointed evaluation. Surjective maps transfer WNU and
special-WNU identities to quotients; injective maps reflect them to subalgebras.
Powers satisfy the identities coordinate by coordinate.
-/

namespace ImpDichotomy.Algebra

variable {D E : Type} {k : ℕ}

theorem OperationHom.map_pointed
    {tD : (Fin k → D) → D} {tE : (Fin k → E) → E}
    (h : OperationHom tD tE) (i : Fin k) (x y : D) :
    h (pointed tD i x y) = pointed tE i (h x) (h y) := by
  unfold pointed
  rw [h.map_operation]
  apply congrArg tE
  funext j
  simp only [oneException, apply_ite h]

theorem OperationHom.wnu_of_surjective
    {tD : (Fin k → D) → D} {tE : (Fin k → E) → E}
    (h : OperationHom tD tE) (hsurj : Function.Surjective h)
    (ht : IsWeakNearUnanimity tD) : IsWeakNearUnanimity tE := by
  refine ⟨h.idempotent_of_surjective hsurj ht.1, ?_⟩
  intro x y i j
  obtain ⟨a, rfl⟩ := hsurj x
  obtain ⟨b, rfl⟩ := hsurj y
  have heq := congrArg h (ht.2 a b i j)
  change h (pointed tD i a b) = h (pointed tD j a b) at heq
  simpa only [h.map_pointed] using heq

theorem OperationHom.wnu_of_injective
    {tD : (Fin k → D) → D} {tE : (Fin k → E) → E}
    (h : OperationHom tD tE) (hinj : Function.Injective h)
    (ht : IsWeakNearUnanimity tE) : IsWeakNearUnanimity tD := by
  constructor
  · intro x
    apply hinj
    rw [h.map_operation]
    exact ht.1 (h x)
  · intro x y i j
    apply hinj
    change h (pointed tD i x y) = h (pointed tD j x y)
    rw [h.map_pointed, h.map_pointed]
    exact ht.2 _ _ _ _

theorem OperationHom.specialWnu_of_surjective
    {tD : (Fin k → D) → D} {tE : (Fin k → E) → E}
    (h : OperationHom tD tE) (hsurj : Function.Surjective h)
    (ht : IsSpecialWeakNearUnanimity tD) : IsSpecialWeakNearUnanimity tE := by
  refine ⟨h.wnu_of_surjective hsurj ht.1, ?_⟩
  intro i x y
  obtain ⟨a, rfl⟩ := hsurj x
  obtain ⟨b, rfl⟩ := hsurj y
  have heq := congrArg h (ht.2 i a b)
  simpa only [h.map_pointed] using heq

theorem OperationHom.specialWnu_of_injective
    {tD : (Fin k → D) → D} {tE : (Fin k → E) → E}
    (h : OperationHom tD tE) (hinj : Function.Injective h)
    (ht : IsSpecialWeakNearUnanimity tE) : IsSpecialWeakNearUnanimity tD := by
  refine ⟨h.wnu_of_injective hinj ht.1, ?_⟩
  intro i x y
  apply hinj
  simpa only [h.map_pointed] using ht.2 i (h x) (h y)

def restrictedInclusionHom {t : (Fin k → D) → D} {B : Set D}
    (hB : IsSubuniverse t B) : OperationHom (restrictedOperation hB) t :=
  ⟨Subtype.val, fun _ => rfl⟩

theorem restrictedOperation_isWeakNearUnanimity
    {t : (Fin k → D) → D} {B : Set D} (hB : IsSubuniverse t B)
    (ht : IsWeakNearUnanimity t) : IsWeakNearUnanimity (restrictedOperation hB) :=
  (restrictedInclusionHom hB).wnu_of_injective Subtype.val_injective ht

theorem restrictedOperation_isSpecialWeakNearUnanimity
    {t : (Fin k → D) → D} {B : Set D} (hB : IsSubuniverse t B)
    (ht : IsSpecialWeakNearUnanimity t) :
    IsSpecialWeakNearUnanimity (restrictedOperation hB) :=
  (restrictedInclusionHom hB).specialWnu_of_injective Subtype.val_injective ht

theorem OperationCongruence.quotientOperation_isWeakNearUnanimity
    {t : (Fin k → D) → D} (c : OperationCongruence t)
    (ht : IsWeakNearUnanimity t) : IsWeakNearUnanimity c.quotientOperation :=
  c.quotientHom.wnu_of_surjective c.quotientHom_surjective ht

theorem OperationCongruence.quotientOperation_isSpecialWeakNearUnanimity
    {t : (Fin k → D) → D} (c : OperationCongruence t)
    (ht : IsSpecialWeakNearUnanimity t) :
    IsSpecialWeakNearUnanimity c.quotientOperation :=
  c.quotientHom.specialWnu_of_surjective c.quotientHom_surjective ht

theorem powerOperation_pointed {X : Type} (t : (Fin k → D) → D)
    (i : Fin k) (x y : X → D) (q : X) :
    pointed (powerOperation t) i x y q = pointed t i (x q) (y q) := by
  unfold pointed powerOperation
  apply congrArg t
  funext j
  simp only [oneException, ite_apply]

theorem powerOperation_isWeakNearUnanimity {X : Type}
    {t : (Fin k → D) → D} (ht : IsWeakNearUnanimity t) :
    IsWeakNearUnanimity (powerOperation (X := X) t) := by
  refine ⟨powerOperation_idempotent ht.1, ?_⟩
  intro x y i j
  funext q
  change pointed (powerOperation t) i x y q = pointed (powerOperation t) j x y q
  rw [powerOperation_pointed, powerOperation_pointed]
  exact ht.2 _ _ _ _

theorem powerOperation_isSpecialWeakNearUnanimity {X : Type}
    {t : (Fin k → D) → D} (ht : IsSpecialWeakNearUnanimity t) :
    IsSpecialWeakNearUnanimity (powerOperation (X := X) t) := by
  refine ⟨powerOperation_isWeakNearUnanimity ht.1, ?_⟩
  intro i x y
  funext q
  simp only [powerOperation_pointed]
  exact ht.2 i (x q) (y q)

theorem productOperation_pointed (tD : (Fin k → D) → D) (tE : (Fin k → E) → E)
    (i : Fin k) (x y : D × E) :
    pointed (productOperation tD tE) i x y =
      (pointed tD i x.1 y.1, pointed tE i x.2 y.2) := by
  apply Prod.ext
  · change tD (fun j => (oneException x y i j).1) = tD (oneException x.1 y.1 i)
    apply congrArg tD
    funext j
    by_cases hj : j = i <;> simp [oneException, hj]
  · change tE (fun j => (oneException x y i j).2) = tE (oneException x.2 y.2 i)
    apply congrArg tE
    funext j
    by_cases hj : j = i <;> simp [oneException, hj]

theorem productOperation_isWeakNearUnanimity
    {tD : (Fin k → D) → D} {tE : (Fin k → E) → E}
    (hD : IsWeakNearUnanimity tD) (hE : IsWeakNearUnanimity tE) :
    IsWeakNearUnanimity (productOperation tD tE) := by
  refine ⟨productOperation_idempotent hD.1 hE.1, ?_⟩
  intro x y i j
  change pointed (productOperation tD tE) i x y = pointed (productOperation tD tE) j x y
  rw [productOperation_pointed, productOperation_pointed]
  exact Prod.ext (hD.2 _ _ _ _) (hE.2 _ _ _ _)

theorem productOperation_isSpecialWeakNearUnanimity
    {tD : (Fin k → D) → D} {tE : (Fin k → E) → E}
    (hD : IsSpecialWeakNearUnanimity tD) (hE : IsSpecialWeakNearUnanimity tE) :
    IsSpecialWeakNearUnanimity (productOperation tD tE) := by
  refine ⟨productOperation_isWeakNearUnanimity hD.1 hE.1, ?_⟩
  intro i x y
  simp only [productOperation_pointed]
  exact Prod.ext (hD.2 i x.1 y.1) (hE.2 i x.2 y.2)

end ImpDichotomy.Algebra
