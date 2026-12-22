import ImpDichotomy.Algebra.MinimalInvariantRelations
import Mathlib.Data.Fin.Tuple.Basic

/-!
# Symmetric reflexive relations and common extensions

The common-extension relation is the construction C_n in Pinsker,
arXiv:math/0211420, Lemmas 2.1.13--2.1.15. Arbitrary coordinate choices
replace injective choices: repeated choices already belong to a totally
reflexive relation. We prove its invariance, symmetry, monotonicity under
coordinate maps, and the exact link between fullness and a nonempty center.
-/

namespace ImpDichotomy.Algebra.OperationClone

variable {D X Y : Type} {n r : ℕ}

def TotallyReflexive (R : Set (Fin n → D)) : Prop :=
  ∀ a : Fin n → D, ¬ Function.Injective a → a ∈ R

def TotallySymmetric (R : Set (Fin n → D)) : Prop :=
  ∀ a ∈ R, ∀ e : Equiv.Perm (Fin n), (fun i => a (e i)) ∈ R

theorem TotallyReflexive.coordinate_map {R : Set (Fin n → D)}
    (hrefl : TotallyReflexive R) (hsym : TotallySymmetric R)
    {a : Fin n → D} (ha : a ∈ R) (e : Fin n → Fin n) : (fun i => a (e i)) ∈ R := by
  classical
  by_cases he : Function.Injective e
  · exact hsym a ha (Equiv.ofBijective e ⟨he, Finite.surjective_of_injective he⟩)
  · apply hrefl
    intro hinj
    apply he
    intro i j hij
    exact hinj (congrArg a hij)

def fullRowCenter (R : Set (Fin (r + 1) → D)) : Set D :=
  {b | ∀ tail : Fin r → D, Fin.cons b tail ∈ R}

def commonExtension (R : Set (Fin (r + 1) → D)) (X : Type) : Set (X → D) :=
  {a | ∃ b : D, ∀ e : Fin r → X, Fin.cons b (fun i => a (e i)) ∈ R}

theorem commonExtension_coordinate_map {R : Set (Fin (r + 1) → D)}
    {a : X → D} (ha : a ∈ commonExtension R X) (e : Y → X) :
    (fun y => a (e y)) ∈ commonExtension R Y := by
  obtain ⟨b, hb⟩ := ha
  exact ⟨b, fun selection => hb (fun i => e (selection i))⟩

theorem commonExtension_symmetric (R : Set (Fin (r + 1) → D)) (n : ℕ) :
    TotallySymmetric (commonExtension R (Fin n)) := by
  intro a ha e
  exact commonExtension_coordinate_map ha e

theorem commonExtension_invariant (C : OperationClone D)
    {R : Set (Fin (r + 1) → D)} (hR : C.Invariant R) (X : Type) :
    C.Invariant (commonExtension R X) := by
  classical
  intro n f hf a ha
  choose b hb using ha
  refine ⟨f b, ?_⟩
  intro e
  have hmem := hR n f hf (fun j => Fin.cons (b j) (fun i => a j (e i))) (fun j => hb j e)
  have heq : powerOperation f (fun j => Fin.cons (b j) (fun i => a j (e i))) =
      Fin.cons (f b) (fun i => f (fun j => a j (e i))) := by
    funext i
    refine Fin.cases ?_ (fun i => ?_) i <;> rfl
  exact heq ▸ hmem

theorem subset_commonExtension {R : Set (Fin (r + 1) → D)}
    (hrefl : TotallyReflexive R) (hsym : TotallySymmetric R) :
    R ⊆ commonExtension R (Fin (r + 1)) := by
  intro a ha
  refine ⟨a 0, ?_⟩
  intro e
  have hmem := hrefl.coordinate_map hsym ha (Fin.cons (0 : Fin (r + 1)) e)
  have heq : (fun i => a ((Fin.cons (0 : Fin (r + 1)) e : Fin (r + 1) → Fin (r + 1)) i)) =
      Fin.cons (a 0) (fun i => a (e i)) := by
    funext i
    refine Fin.cases ?_ (fun i => ?_) i <;> rfl
  exact heq ▸ hmem

theorem commonExtension_full_of_center_nonempty {R : Set (Fin (r + 1) → D)}
    (hne : (fullRowCenter R).Nonempty) (X : Type) : commonExtension R X = Set.univ := by
  obtain ⟨b, hb⟩ := hne
  apply Set.Subset.antisymm (Set.subset_univ _)
  intro a ha
  exact ⟨b, fun e => hb (fun i => a (e i))⟩

theorem center_nonempty_of_commonExtension_full {R : Set (Fin (r + 1) → D)}
    (hfull : commonExtension R D = Set.univ) : (fullRowCenter R).Nonempty := by
  have hid : (fun x : D => x) ∈ commonExtension R D := hfull.symm ▸ Set.mem_univ _
  exact hid

theorem commonExtension_full_iff_center_nonempty (R : Set (Fin (r + 1) → D)) :
    commonExtension R D = Set.univ ↔ (fullRowCenter R).Nonempty :=
  ⟨center_nonempty_of_commonExtension_full,
    fun hne => commonExtension_full_of_center_nonempty hne D⟩

theorem commonExtension_reindex_full {R : Set (Fin (r + 1) → D)}
    (e : X ≃ Y) (hfull : commonExtension R X = Set.univ) :
    commonExtension R Y = Set.univ := by
  apply Set.Subset.antisymm (Set.subset_univ _)
  intro a ha
  have hmem : (fun x => a (e x)) ∈ commonExtension R X := hfull.symm ▸ Set.mem_univ _
  have hout := commonExtension_coordinate_map hmem e.symm
  simpa only [e.apply_symm_apply] using hout

theorem fullRowCenter_ne_univ_of_proper {R : Set (Fin (r + 1) → D)}
    (hproper : R ≠ Set.univ) : fullRowCenter R ≠ Set.univ := by
  intro hfull
  apply hproper
  apply Set.Subset.antisymm (Set.subset_univ _)
  intro a ha
  have ha₀ : a 0 ∈ fullRowCenter R := hfull.symm ▸ Set.mem_univ _
  have hmem := ha₀ (Fin.tail a)
  simpa only [Fin.cons_self_tail] using hmem

end ImpDichotomy.Algebra.OperationClone
