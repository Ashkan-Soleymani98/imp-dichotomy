import ImpDichotomy.CSP.CoreBlockNeutrality

/-!
# One actual special-WNU term for all heterogeneous coordinates

Apply the proved finite WNU normalization to the actual product algebra.
The surjective coordinate homomorphisms transport the same syntactic term
to every coordinate. Term evaluation proves compatibility of the actual
original table with those coordinate operations.
-/

namespace ImpDichotomy.CSP.Relations

open Algebra

variable {I : Type} {A : I → Type} {k : ℕ}

def coordinateHom (w : ∀ i,(Fin k → A i) → A i) (i : I) :
    OperationHom (productOperation w) (w i) where
  toFun := fun a => a i
  map_operation := fun _ => rfl

theorem coordinateHom_surjective [DecidableEq I] (w : ∀ i,(Fin k → A i) → A i)
    (base : ∀ i,A i) (i : I) : Function.Surjective (coordinateHom w i) :=
  fun a => ⟨Function.update base i a,Function.update_self _ _ _⟩

theorem productOperation_wnu (w : ∀ i,(Fin k → A i) → A i)
    (hw : ∀ i,IsWeakNearUnanimity (w i)) : IsWeakNearUnanimity (productOperation w) := by
  constructor
  · intro a
    funext i
    exact (hw i).1 (a i)
  · intro a b p q
    funext i
    have hargs (r : Fin k) : (fun slot => oneException a b r slot i)=oneException (a i) (b i) r := by
      funext slot
      by_cases hs : slot=r <;> simp only [oneException,hs,if_true,if_false]
    change w i (fun slot => oneException a b p slot i)=w i (fun slot => oneException a b q slot i)
    rw [hargs,hargs]
    exact (hw i).2 (a i) (b i) p q

def coordinateTermHom (w : ∀ i,(Fin k → A i) → A i) {r : ℕ}
    (term : AlgebraTerm k (Fin r)) (i : I) :
    OperationHom (term.operation (productOperation w)) (term.operation (w i)) where
  toFun := fun a => a i
  map_operation := fun a => (coordinateHom w i).map_term term a

theorem coordinateTermHom_surjective [DecidableEq I] (w : ∀ i,(Fin k → A i) → A i)
    {r : ℕ} (term : AlgebraTerm k (Fin r)) (base : ∀ i,A i) (i : I) :
    Function.Surjective (coordinateTermHom w term i) :=
  fun a => ⟨Function.update base i a,Function.update_self _ _ _⟩

theorem exists_common_special_term [Finite I] [∀ i,Finite (A i)] [DecidableEq I]
    (w : ∀ i,(Fin k → A i) → A i) (hk : 3≤k)
    (hw : ∀ i,IsWeakNearUnanimity (w i)) (base : ∀ i,A i) :
    ∃ r : ℕ,3≤r ∧ ∃ term : AlgebraTerm k (Fin r),
      ∀ i,IsSpecialWeakNearUnanimity (term.operation (w i)) := by
  classical
  letI := Fintype.ofFinite (∀ i,A i)
  obtain ⟨r,hr,term,ht⟩ := weakNearUnanimity_exists_special_term hk (productOperation_wnu w hw)
  refine ⟨r,hr,term,?_⟩
  intro i
  exact (coordinateTermHom w term i).specialWnu_of_surjective
    (coordinateTermHom_surjective w term base i) ht

theorem product_table_closed_under_term {R : Set (∀ i,A i)}
    (w : ∀ i,(Fin k → A i) → A i) (hR : IsSubuniverse (productOperation w) R)
    {r : ℕ} (term : AlgebraTerm k (Fin r)) :
    IsSubuniverse (productOperation (fun i => term.operation (w i))) R := by
  intro rows hrows
  have h := hR.term_mem term rows hrows
  have heq : term.operation (productOperation w) rows=
      productOperation (fun i => term.operation (w i)) rows := by
    funext i
    exact eval_productOperation w term rows i
  exact heq ▸ h

end ImpDichotomy.CSP.Relations
