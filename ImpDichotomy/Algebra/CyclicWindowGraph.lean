import ImpDichotomy.Algebra.CyclicProductInduction
import ImpDichotomy.Algebra.SmoothDigraphPaths

/-!
# The graph of consecutive prefix windows

The compatible smooth digraph used in BK Claims 4.13 and 4.14.
-/

namespace ImpDichotomy.CyclicWindowGraph

open Algebra CyclicCriterion CyclicProjections CyclicProductInduction
open Algebra.SmoothDigraph

variable {D : Type} {k p : ℕ}

def windowGraph (R : Set (ZMod p → D)) (n : ℕ) : Set (prefixSet R n × prefixSet R n) :=
  {ab | ∃ v ∈ R, prefixTuple n v = ab.1.val ∧ prefixTuple n (rotate 1 v) = ab.2.val}

theorem windowGraph_compatible {t : (Fin k → D) → D}
    {R : Set (ZMod p → D)} (hclosed : ClosedUnder t R) (n : ℕ) :
    CompatibleRelation (restrictedOperation (prefixSet_isSubuniverse hclosed n))
      (restrictedOperation (prefixSet_isSubuniverse hclosed n)) (windowGraph R n) := by
  classical
  intro a b hab
  choose v hv hva hvb using hab
  refine ⟨fun i => t (fun j => v j i), hclosed v hv, ?_, ?_⟩
  · funext i
    exact congrArg t (funext (fun j => congrFun (hva j) i))
  · funext i
    exact congrArg t (funext (fun j => congrFun (hvb j) i))

theorem windowGraph_subdirect {R : Set (ZMod p → D)}
    (hshift : TranslationInvariant R) (n : ℕ) : IsSubdirect (windowGraph R n) := by
  constructor
  · intro a
    obtain ⟨v, hv, hva⟩ := a.property
    exact ⟨⟨prefixTuple n (rotate 1 v), rotate 1 v, hshift v hv _, rfl⟩,
      v, hv, hva, rfl⟩
  · intro b
    obtain ⟨v, hv, hvb⟩ := b.property
    refine ⟨⟨prefixTuple n (rotate (-1) v), rotate (-1) v, hshift v hv _, rfl⟩,
      rotate (-1) v, hshift v hv _, rfl, ?_⟩
    simpa only [rotate_rotate, add_neg_cancel, rotate_zero] using hvb

def shiftAppend {X : Type} {n : ℕ} (a : Fin (n + 1) → X) (b : X) : Fin (n + 1) → X :=
  Fin.snoc (Fin.tail a) b

@[simp]
theorem shiftAppend_castSucc {X : Type} {n : ℕ} (a : Fin (n + 1) → X) (b : X) (i : Fin n) :
    shiftAppend a b i.castSucc = a i.succ := Fin.snoc_castSucc _ _ _

@[simp]
theorem shiftAppend_last {X : Type} {n : ℕ} (a : Fin (n + 1) → X) (b : X) :
    shiftAppend a b (Fin.last n) = b := Fin.snoc_last _ _

theorem nextPrefix_eq_shiftAppend (n : ℕ) (a : ZMod p → D) :
    prefixTuple (n + 1) (rotate 1 a) =
      shiftAppend (prefixTuple (n + 1) a) (a ((n + 1 : ℕ) : ZMod p)) := by
  funext i
  refine Fin.lastCases ?_ (fun j => ?_) i
  · simp only [shiftAppend_last, prefixTuple, rotate, Fin.val_last, Nat.cast_add, Nat.cast_one]
  · simp only [shiftAppend_castSucc, prefixTuple, rotate, Fin.coe_castSucc, Fin.val_succ,
      Nat.cast_add, Nat.cast_one]

theorem shiftAppend_mem_prefixSet {R : Set (ZMod p → D)} (hshift : TranslationInvariant R)
    (n : ℕ) (a : prefixSet R (n + 1)) (b : D)
    (hab : (a, b) ∈ extensionRelation R (n + 1)) :
    shiftAppend a.val b ∈ prefixSet R (n + 1) := by
  obtain ⟨v, hv, hva, hvb⟩ := hab
  refine ⟨rotate 1 v, hshift v hv _, ?_⟩
  rw [nextPrefix_eq_shiftAppend, hva, hvb]

theorem windowGraph_edge_of_extension {R : Set (ZMod p → D)} (hshift : TranslationInvariant R)
    (n : ℕ) (a : prefixSet R (n + 1)) (b : D)
    (hab : (a, b) ∈ extensionRelation R (n + 1)) :
    (a, ⟨shiftAppend a.val b, shiftAppend_mem_prefixSet hshift n a b hab⟩) ∈
      windowGraph R (n + 1) := by
  obtain ⟨v, hv, hva, hvb⟩ := hab
  refine ⟨v, hv, hva, ?_⟩
  change prefixTuple (n + 1) (rotate 1 v) = shiftAppend a.val b
  rw [nextPrefix_eq_shiftAppend, hva, hvb]

def TailAgree {X : Type} (N q : ℕ) (a b : Fin N → X) : Prop :=
  ∀ i : Fin N, N - q ≤ i.val → a i = b i

theorem tailAgree_zero {X : Type} {N : ℕ} (a b : Fin N → X) : TailAgree N 0 a b := by
  intro i hi
  omega

theorem TailAgree.shiftAppend {X : Type} {n q : ℕ} {a b : Fin (n + 1) → X}
    (h : TailAgree (n + 1) q a b) (c : X) :
    TailAgree (n + 1) (q + 1) (shiftAppend a c) (shiftAppend b c) := by
  intro i
  refine Fin.lastCases ?_ (fun j => ?_) i
  · intro hi
    simp only [shiftAppend_last]
  · intro hi
    rw [shiftAppend_castSucc, shiftAppend_castSucc]
    apply h j.succ
    change n + 1 - q ≤ j.val + 1
    change n + 1 - (q + 1) ≤ j.val at hi
    omega

theorem TailAgree.eq {X : Type} {N : ℕ} {a b : Fin N → X}
    (h : TailAgree N N a b) : a = b := by
  funext i
  exact h i (by omega)

end ImpDichotomy.CyclicWindowGraph
