import ImpDichotomy.CSP.OriginalBlockSumAlgebras
import ImpDichotomy.Algebra.LinearHomomorphicImages

/-!
# Polynomially complete coordinates and actual common contexts

A compatible relation containing all constants and all tuples over two
distinct values is full in a polynomially complete algebra. We apply this
to the literal relation of values sharing one context in the deletion
hull. No assertion about arbitrary affine subalgebras is used.
-/

namespace ImpDichotomy.CSP.Relations

open Algebra

theorem polynomialTerm_mem_of_constants
    {D : Type} {k m v : ℕ} {w : (Fin k → D) → D}
    {S : Set (Fin m → D)} (hS : IsSubuniverse (powerOperation w) S)
    (hconst : ∀ d : D,(fun _ => d) ∈ S)
    (term : PolynomialTerm k D (Fin v)) (rows : Fin v → Fin m → D)
    (hrows : ∀ p,rows p ∈ S) :
    (fun j => term.eval w (fun p => rows p j)) ∈ S := by
  induction term with
  | var p => exact hrows p
  | constant d => exact hconst d
  | node children ih => exact hS _ ih

theorem PolynomiallyComplete.full_of_two_values
    {D : Type} {k m : ℕ} {w : (Fin k → D) → D}
    (hpc : Algebra.PolynomiallyComplete w)
    {S : Set (Fin m → D)} (hS : IsSubuniverse (powerOperation w) S)
    (hconst : ∀ d : D,(fun _ => d) ∈ S)
    (a b : D) (hab : a ≠ b)
    (hpair : ∀ x : Fin m → D,(∀ j,x j=a ∨ x j=b) → x ∈ S) :
    S=Set.univ := by
  classical
  apply Set.eq_univ_of_forall
  intro y
  let column : Fin m → Fin m → D := fun j p => if j=p then b else a
  have hinj : Function.Injective column := by
    intro i j h
    by_contra hij
    have hi := congrFun h i
    have hji : j ≠ i := Ne.symm hij
    have : b=a := by simpa only [column,if_pos rfl,if_neg hji] using hi
    exact hab this.symm
  let f : (Fin m → D) → D := fun x =>
    if h : ∃ j,column j=x then y h.choose else a
  have hf (j : Fin m) : f (column j)=y j := by
    dsimp only [f]
    rw [dif_pos ⟨j,rfl⟩]
    exact congrArg y (hinj (Exists.choose_spec (show ∃ l,column l=column j from ⟨j,rfl⟩)))
  obtain ⟨term,hterm⟩ := hpc m f
  let rows : Fin m → Fin m → D := fun p j => column j p
  have hrows (p : Fin m) : rows p ∈ S := by
    apply hpair
    intro j
    by_cases h : j=p
    · exact Or.inr (if_pos h)
    · exact Or.inl (if_neg h)
  have hmem := polynomialTerm_mem_of_constants hS hconst term rows hrows
  have heq : (fun j => term.eval w (fun p => rows p j))=y := by
    funext j
    exact (hterm (column j)).trans (hf j)
  exact heq ▸ hmem

namespace CoordinateBlocks

variable {I : Type} {A : I → Type} [DecidableEq I]

/-- The values in a tuple all occur at one coordinate above one literal
deletion-hull context. The context may depend on the whole tuple. -/
def commonHullContext (R : Set (∀ i,A i)) (i : I) (m : ℕ) : Set (Fin m → A i) :=
  {values | ∃ context : ∀ i,A i,context ∈ deletionHull R ∧
    ∀ p,Function.update context i (values p) ∈ deletionHull R}

theorem commonHullContext_closed
    {k m : ℕ} (w : ∀ i,(Fin k → A i) → A i)
    {R : Set (∀ i,A i)} (hR : IsSubuniverse (productOperation w) R) (i : I) :
    IsSubuniverse (powerOperation (w i)) (commonHullContext R i m) := by
  classical
  intro values hvalues
  choose context hcontext hupdates using hvalues
  refine ⟨productOperation w context,deletionHull_closed w hR _ hcontext,?_⟩
  intro p
  have h := deletionHull_closed w hR
    (fun q => Function.update (context q) i (values q p)) (fun q => hupdates q p)
  have heq : productOperation w (fun q => Function.update (context q) i (values q p))=
      Function.update (productOperation w context) i (w i (fun q => values q p)) := by
    funext j
    by_cases hji : j=i
    · subst j
      simp only [productOperation,Function.update_self]
    · simp only [productOperation,Function.update_of_ne hji]
  exact heq ▸ h

theorem commonHullContext_constants
    {R : Set (∀ i,A i)} (hsub : IsSubdirectRelation R) (i : I) (m : ℕ) (b : A i) :
    (fun _ : Fin m => b) ∈ commonHullContext R i m := by
  obtain ⟨context,hcontext,hvalue⟩ := hsub i b
  have hhull := subset_deletionHull R hcontext
  refine ⟨context,hhull,?_⟩
  intro p
  rw [← hvalue,Function.update_eq_self]
  exact hhull

theorem commonHullContext_pair
    {R : Set (∀ i,A i)} {context : ∀ i,A i}
    (hcontext : context ∈ deletionHull R) (i : I) (b : A i)
    (hb : Function.update context i b ∈ deletionHull R) (m : ℕ)
    (values : Fin m → A i) (hvalues : ∀ p,values p=context i ∨ values p=b) :
    values ∈ commonHullContext R i m := by
  refine ⟨context,hcontext,?_⟩
  intro p
  rcases hvalues p with h | h
  · rw [h,Function.update_eq_self]
    exact hcontext
  · exact h ▸ hb

theorem polynomiallyComplete_commonHullContext_full
    {k m : ℕ} (w : ∀ i,(Fin k → A i) → A i)
    {R : Set (∀ i,A i)} (hR : IsSubuniverse (productOperation w) R)
    (hsub : IsSubdirectRelation R) (i : I)
    (hpc : Algebra.PolynomiallyComplete (w i))
    {context : ∀ i,A i} (hcontext : context ∈ deletionHull R)
    (b : A i) (hb : Function.update context i b ∈ deletionHull R)
    (hne : context i ≠ b) : commonHullContext R i m=Set.univ :=
  PolynomiallyComplete.full_of_two_values hpc (commonHullContext_closed w hR i)
    (commonHullContext_constants hsub i m) (context i) b hne
    (commonHullContext_pair hcontext i b hb m)

end CoordinateBlocks
end ImpDichotomy.CSP.Relations
