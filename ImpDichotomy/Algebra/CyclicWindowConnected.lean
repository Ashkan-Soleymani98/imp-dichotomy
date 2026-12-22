import ImpDichotomy.Algebra.CyclicWindowGraph

/-!
# Connectivity of an absorbing power in the window graph

Barto--Kozik Claim 4.13. Successive common appended coordinates erase the
initial window after its length many steps. Tail agreement makes the finite
coalescence argument explicit.
-/

namespace ImpDichotomy.CyclicWindowConnected

open Algebra CyclicCriterion CyclicLifting CyclicProjections CyclicProperFork
open CyclicWindowGraph Algebra.SmoothDigraph

variable {D : Type} {k p : ℕ}

theorem shiftAppend_mem_product {n : ℕ} {sets : Fin (n + 1) → Set D}
    {a : Fin (n + 1) → D} {X : Set D} {b : D}
    (ha : a ∈ productSubset sets) (hb : b ∈ X) :
    shiftAppend a b ∈ productSubset (shiftAppend sets X) := by
  intro i
  refine Fin.lastCases ?_ (fun j => ?_) i
  · simpa only [shiftAppend_last] using hb
  · simpa only [shiftAppend_castSucc] using ha j.succ

theorem shifted_product_subset_prefix {R : Set (ZMod p → D)}
    (hshift : TranslationInvariant R) (n : ℕ) (sets : Fin (n + 1) → Set D)
    (hsets : ∀ i, (sets i).Nonempty)
    (hin : productSubset sets ⊆ prefixSet R (n + 1)) (X : Set D)
    (hprod : subtypeSubset (prefixSet R (n + 1)) (productSubset sets) ×ˢ X ⊆
      extensionRelation R (n + 1)) :
    productSubset (shiftAppend sets X) ⊆ prefixSet R (n + 1) := by
  intro a ha
  obtain ⟨b, hb⟩ := hsets 0
  let v : Fin (n + 1) → D := Fin.cons b (Fin.init a)
  have hv : v ∈ productSubset sets := by
    intro i
    refine Fin.cases ?_ (fun j => ?_) i
    · exact hb
    · simpa only [v, Fin.cons_succ, Fin.init, shiftAppend_castSucc] using ha j.castSucc
  let x : prefixSet R (n + 1) := ⟨v, hin hv⟩
  have hab : (x, a (Fin.last n)) ∈ extensionRelation R (n + 1) :=
    hprod ⟨hv, by simpa only [shiftAppend_last] using ha (Fin.last n)⟩
  have hmem := shiftAppend_mem_prefixSet hshift n x (a (Fin.last n)) hab
  have heq : shiftAppend v (a (Fin.last n)) = a := by
    simp only [shiftAppend, v, Fin.tail_cons, Fin.snoc_init_self]
  exact heq ▸ hmem

theorem exists_uniform_shift_partner [Fintype D]
    {t : (Fin k → D) → D} (hk : 0 < k) (ht : IsTaylor t)
    {R : Set (ZMod p → D)} (hshift : TranslationInvariant R) (hclosed : ClosedUnder t R)
    (hfull : coordinateProjection R 0 = Set.univ) (n : ℕ)
    (hlinked : IsLinked (extensionRelation R (n + 1)))
    (hP2 : MinimalProductProperty t R (n + 1))
    (sets : Fin (n + 1) → Set D) (hsets : ∀ i, IsMinimalAbsorbing t Set.univ (sets i))
    (hM : IsMinimalAbsorbing (powerOperation t) (prefixSet R (n + 1)) (productSubset sets)) :
    ∃ X : Set D, IsMinimalAbsorbing t Set.univ X ∧
      (subtypeSubset (prefixSet R (n + 1)) (productSubset sets) ×ˢ X ⊆
        extensionRelation R (n + 1)) ∧
      IsMinimalAbsorbing (powerOperation t) (prefixSet R (n + 1))
        (productSubset (shiftAppend sets X)) := by
  classical
  have hMsub := IsMinimalAbsorbing.subtype (prefixSet_isSubuniverse hclosed (n + 1)) hM
  have htPrefix := isTaylor_restrictedOperation (prefixSet_isSubuniverse hclosed (n + 1))
    (powerOperation_isTaylor (X := Fin (n + 1)) ht)
  obtain ⟨X, hX, hprod⟩ := hMsub.exists_partner htPrefix.1 ht.1
    (AlgebraTerm.node (fun i => AlgebraTerm.var i)) hk htPrefix
    (extensionRelation_compatible hclosed (n + 1))
    (extensionRelation_subdirect hshift hfull (n + 1)) hlinked
  have hnewsets (i : Fin (n + 1)) : IsMinimalAbsorbing t Set.univ (shiftAppend sets X i) := by
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simpa only [shiftAppend_last] using hX
    · simpa only [shiftAppend_castSucc] using hsets j.succ
  have hnewin := shifted_product_subset_prefix hshift n sets
    (fun i => (hsets i).nonempty) hM.absorbs.subset X hprod
  have hex (i : Fin (n + 1)) : ∃ a : D, a ∈ shiftAppend sets X i := (hnewsets i).nonempty
  choose a ha using hex
  exact ⟨X, hX, hprod, hP2 _ hnewsets ⟨a, hnewin ha, ha⟩⟩

/-- Claim 4.13: all vertices in the minimal absorbing power lie in one weak
component of the compatible smooth window graph. -/
theorem power_weakConnected [Fintype D]
    {t : (Fin k → D) → D} (hk : 0 < k) (ht : IsTaylor t)
    {R : Set (ZMod p → D)} (hshift : TranslationInvariant R) (hclosed : ClosedUnder t R)
    (hfull : coordinateProjection R 0 = Set.univ) (n : ℕ)
    (hlinked : IsLinked (extensionRelation R (n + 1)))
    (hP2 : MinimalProductProperty t R (n + 1))
    {I : Set D} (hI : IsMinimalAbsorbing t Set.univ I)
    (hpower : IsMinimalAbsorbing (powerOperation t) (prefixSet R (n + 1))
      (powerSubset I (Fin (n + 1))))
    (a b : prefixSet R (n + 1))
    (ha : a.val ∈ powerSubset I (Fin (n + 1))) (hb : b.val ∈ powerSubset I (Fin (n + 1))) :
    WeakConnected (windowGraph R (n + 1)) a b := by
  classical
  let Inputs := {v : prefixSet R (n + 1) // v.val ∈ powerSubset I (Fin (n + 1))}
  have hcoalesce : ∀ q : ℕ, ∃ sets : Fin (n + 1) → Set D,
      (∀ i, IsMinimalAbsorbing t Set.univ (sets i)) ∧
      IsMinimalAbsorbing (powerOperation t) (prefixSet R (n + 1)) (productSubset sets) ∧
      ∃ f : Inputs → prefixSet R (n + 1), (∀ v, (f v).val ∈ productSubset sets) ∧
        (∀ v, WeakConnected (windowGraph R (n + 1)) v.val (f v)) ∧
        ∀ v w, TailAgree (n + 1) q (f v).val (f w).val := by
    intro q
    induction q with
    | zero =>
      exact ⟨fun _ => I, fun _ => hI, hpower, fun v => v.val,
        fun v => v.property, fun v => WeakConnected.refl _ _,
        fun v w => tailAgree_zero _ _⟩
    | succ q ih =>
      obtain ⟨sets, hsets, hM, f, hfM, hfWeak, hfTail⟩ := ih
      obtain ⟨X, hX, hprod, hnewM⟩ := exists_uniform_shift_partner hk ht hshift hclosed
        hfull n hlinked hP2 sets hsets hM
      obtain ⟨x, hx⟩ := hX.nonempty
      have hfx (v : Inputs) : (f v, x) ∈ extensionRelation R (n + 1) := hprod ⟨hfM v, hx⟩
      let g : Inputs → prefixSet R (n + 1) := fun v =>
        ⟨shiftAppend (f v).val x, shiftAppend_mem_prefixSet hshift n (f v) x (hfx v)⟩
      refine ⟨shiftAppend sets X, ?_, hnewM, g, ?_, ?_, ?_⟩
      · intro i
        refine Fin.lastCases ?_ (fun j => ?_) i
        · simpa only [shiftAppend_last] using hX
        · simpa only [shiftAppend_castSucc] using hsets j.succ
      · intro v
        exact shiftAppend_mem_product (hfM v) hx
      · intro v
        have hedge : (f v, g v) ∈ windowGraph R (n + 1) :=
          windowGraph_edge_of_extension hshift n (f v) x (hfx v)
        exact (hfWeak v).trans ⟨[true], (walk_singleton _ true _ _).mpr hedge⟩
      · intro v w
        exact (hfTail v w).shiftAppend x
  obtain ⟨sets, hsets, hM, f, hfM, hfWeak, hfTail⟩ := hcoalesce (n + 1)
  let a' : Inputs := ⟨a, ha⟩
  let b' : Inputs := ⟨b, hb⟩
  have heq : f a' = f b' := Subtype.ext (hfTail a' b').eq
  have hback : WeakConnected (windowGraph R (n + 1)) (f a') b := by
    rw [heq]
    exact (hfWeak b').symm
  exact (hfWeak a').trans hback

end ImpDichotomy.CyclicWindowConnected
