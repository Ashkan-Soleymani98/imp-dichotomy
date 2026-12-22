import ImpDichotomy.Algebra.Subalgebras
import Mathlib.Data.Set.Card
import Mathlib.Data.Set.Finite.Lemmas

/-!
# Critical compatible relations are key relations

This proves the critical-to-key step in Zhuk, arXiv:1704.01914v11,
Section 6.4, following the term argument of arXiv:1501.04597, Lemma 2.4.
The coordinate algebras may have different carriers.  The compatible cover
and its term witnesses are proved to exist; no relational-clone generation
theorem, cover principle, or CSP solver is assumed.

Empty relations, empty coordinate carriers, and zero coordinates are allowed.
Properness is part of meet irreducibility, so the full relation is excluded.
-/

namespace ImpDichotomy.CSP.Relations

open Algebra

variable {V : Type} {k : ℕ}

/-- Binary meet irreducibility among compatible relations, with the top
relation excluded.  On a finite carrier this gives a least strict cover. -/
structure IsMeetIrreducible (t : (Fin k → V) → V) (R : Set V) : Prop where
  closed : IsSubuniverse t R
  proper : R ≠ Set.univ
  irreducible : ∀ S T : Set V, IsSubuniverse t S → IsSubuniverse t T →
    R = S ∩ T → R = S ∨ R = T

/-- A finite meet-irreducible compatible relation has a unique least strict
compatible extension. -/
theorem IsMeetIrreducible.exists_cover [Finite V]
    {t : (Fin k → V) → V} {R : Set V} (hR : IsMeetIrreducible t R) :
    ∃ S : Set V, IsSubuniverse t S ∧ R ⊂ S ∧
      ∀ T : Set V, IsSubuniverse t T → R ⊂ T → S ⊆ T := by
  classical
  let larger : Set (Set V) := {S | IsSubuniverse t S ∧ R ⊂ S}
  have hne : larger.Nonempty :=
    ⟨Set.univ, isSubuniverse_univ t, Set.ssubset_iff_subset_ne.mpr
      ⟨Set.subset_univ R, hR.proper⟩⟩
  obtain ⟨S, hS, hmin⟩ := Set.exists_min_image larger Set.ncard
    (Set.toFinite larger) hne
  refine ⟨S, hS.1, hS.2, ?_⟩
  intro T hT hRT
  have hRinter : R ⊆ S ∩ T := fun a ha => ⟨hS.2.le ha, hRT.le ha⟩
  have hinter : R ⊂ S ∩ T := by
    apply Set.ssubset_iff_subset_ne.mpr
    refine ⟨hRinter, ?_⟩
    intro heq
    rcases hR.irreducible S T hS.1 hT heq with h | h
    · exact hS.2.ne h
    · exact hRT.ne h
  have hcard : S.ncard ≤ (S ∩ T).ncard :=
    hmin (S ∩ T) ⟨hS.1.inter hT, hinter⟩
  have heq : S ∩ T = S :=
    Set.eq_of_subset_of_ncard_le Set.inter_subset_left hcard
  intro a ha
  exact (heq.symm ▸ ha).2

/-- One fixed outside tuple belongs to every strict compatible extension. -/
theorem IsMeetIrreducible.exists_common_outside [Finite V]
    {t : (Fin k → V) → V} {R : Set V} (hR : IsMeetIrreducible t R) :
    ∃ b : V, b ∉ R ∧ ∀ S : Set V, IsSubuniverse t S → R ⊂ S → b ∈ S := by
  obtain ⟨S, hS, hRS, hleast⟩ := hR.exists_cover
  obtain ⟨b, hbS, hbR⟩ := Set.exists_of_ssubset hRS
  exact ⟨b, hbR, fun T hT hRT => hleast T hT hRT hbS⟩

variable {I : Type} {A : I → Type}

/-- Coordinatewise product of a family of one-operation algebras. -/
def productOperation (w : ∀ i, (Fin k → A i) → A i) :
    (Fin k → ∀ i, A i) → ∀ i, A i :=
  fun a i => w i (fun j => a j i)

theorem eval_productOperation {Y : Type} (w : ∀ i, (Fin k → A i) → A i)
    (term : AlgebraTerm k Y) (a : Y → ∀ i, A i) (i : I) :
    term.eval (productOperation w) a i = term.eval (w i) (fun y => a y i) := by
  induction term with
  | var y => rfl
  | node children ih =>
    change w i (fun j => (children j).eval (productOperation w) a i) = _
    exact congrArg (w i) (funext ih)

abbrev UnaryVector (A : I → Type) := ∀ i, A i → A i

def applyVector (f : UnaryVector A) (a : ∀ i, A i) : ∀ i, A i :=
  fun i => f i (a i)

def PreservesVector (R : Set (∀ i, A i)) (f : UnaryVector A) : Prop :=
  ∀ a ∈ R, applyVector f a ∈ R

def IsKeyTuple (R : Set (∀ i, A i)) (b : ∀ i, A i) : Prop :=
  b ∉ R ∧ ∀ a ∉ R, ∃ f : UnaryVector A, PreservesVector R f ∧ applyVector f a = b

def IsKey (R : Set (∀ i, A i)) : Prop := ∃ b, IsKeyTuple R b

/-- A generated extension by one tuple is reached by a unary vector map
preserving the original compatible relation.  The term is instantiated with
fixed original tuples and the coordinate of the single added tuple. -/
theorem vector_of_mem_generated_insert
    (w : ∀ i, (Fin k → A i) → A i) {R : Set (∀ i, A i)}
    (hR : IsSubuniverse (productOperation w) R) {a b : ∀ i, A i}
    (hb : b ∈ generated (productOperation w) (insert a R)) :
    ∃ f : UnaryVector A, PreservesVector R f ∧ applyVector f a = b := by
  classical
  obtain ⟨term, hterm⟩ := hb
  let values : (∀ i, A i) → ↥(insert a R : Set (∀ i, A i)) → (∀ i, A i) :=
    fun x g => if g.val = a then x else g.val
  let f : UnaryVector A := fun i x =>
    term.eval (w i) (fun g => if g.val = a then x else g.val i)
  have heval (x : ∀ i, A i) :
      applyVector f x = term.eval (productOperation w) (values x) := by
    funext i
    rw [eval_productOperation]
    change term.eval (w i) _ = term.eval (w i) _
    congr 1
    funext g
    dsimp only [values]
    split_ifs <;> rfl
  refine ⟨f, ?_, ?_⟩
  · intro x hx
    rw [heval]
    apply hR.term_mem
    intro g
    dsimp only [values]
    split_ifs with h
    · exact hx
    · exact (Set.mem_insert_iff.mp g.property).resolve_left h
  · rw [heval]
    have hv : values a = Subtype.val := by
      funext g
      dsimp only [values]
      split_ifs with h
      · exact h.symm
      · rfl
    rw [hv]
    exact hterm

/-- The key-relation theorem for finite heterogeneous coordinate algebras. -/
theorem IsMeetIrreducible.isKey [Finite (∀ i, A i)]
    {w : ∀ i, (Fin k → A i) → A i} {R : Set (∀ i, A i)}
    (hR : IsMeetIrreducible (productOperation w) R) : IsKey R := by
  obtain ⟨b, hbR, hb⟩ := hR.exists_common_outside
  refine ⟨b, hbR, ?_⟩
  intro a ha
  apply vector_of_mem_generated_insert w hR.closed
  apply hb _ (isSubuniverse_generated _ _)
  apply Set.ssubset_iff_subset_ne.mpr
  refine ⟨(Set.subset_insert a R).trans (subset_generated _ _), ?_⟩
  intro heq
  have ha' : a ∈ generated (productOperation w) (insert a R) :=
    subset_generated _ _ (Set.mem_insert a R)
  exact ha (heq.symm ▸ ha')

end ImpDichotomy.CSP.Relations
