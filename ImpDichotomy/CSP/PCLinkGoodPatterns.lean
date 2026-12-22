import ImpDichotomy.CSP.PCLinkCoordinates

/-!
# Actual pairwise class feasibility in source8.8

Three concrete gadget solutions have only one possibly unreduced
internal copy each, at three distinct copy positions.  Any two tested
coordinates avoid one such position.  Minimal PC classes then prove
that this actual solution lies in both prescribed quotient-class fibers.
-/

namespace ImpDichotomy.CSP.AlgebraicReductions.PCLink

open Algebra Relations

variable {D Y : Type} {A : Y → Type} {k : ℕ}

def bodyDomains (B : Set D) (C : ∀ y, Set (A y)) : ∀ z, Set (BodyCarrier D A z)
  | none => B
  | some y => C y

def goodPattern (a b : D) (aa ab bb ba : ∀ y, A y) (r : Fin 3) : Assignment D (∀ y, A y) :=
  ![allA a aa ba, allB b ab bb, mixedPattern a b aa ab bb] r

def badCopy (r : Fin 3) : Fin 4 := ![3, 0, 2] r

theorem badCopy_avoiding (p q : Fin 4) : ∃ r : Fin 3, badCopy r ≠ p ∧ badCopy r ≠ q := by
  have h : ∀ p q : Fin 4, ∃ r : Fin 3, badCopy r ≠ p ∧ badCopy r ≠ q := by decide
  exact h p q

theorem goodPattern_mem {R : D → D → (∀ y, A y) → Prop} {B : Set D}
    {a b : D} {aa ab bb ba : ∀ y, A y} (ha : a ∈ B) (hb : b ∈ B)
    (haa : R a a aa) (hab : R a b ab) (hbb : R b b bb) (hba : R b a ba) (r : Fin 3) :
    goodPattern a b aa ab bb ba r ∈ gadget R B a b := by
  fin_cases r
  · exact allA_mem ha haa hba
  · exact allB_mem hb hab hbb
  · exact mixedPattern_mem ha haa hab hbb

theorem goodPattern_endpoint_mem {B : Set D} {a b : D} (ha : a ∈ B) (hb : b ∈ B)
    (aa ab bb ba : ∀ y, A y) (r : Fin 3) (j : Fin 3) :
    (goodPattern a b aa ab bb ba r).1 j ∈ B := by
  fin_cases r <;> fin_cases j
  all_goals first | exact ha | exact hb

theorem goodPattern_internal_mem (C : ∀ y, Set (A y)) (a b : D)
    {aa bb : ∀ y, A y} (haa : aa ∈ domainProduct C) (hbb : bb ∈ domainProduct C)
    (ab ba : ∀ y, A y) (r : Fin 3) (copy : Fin 4) (hc : copy ≠ badCopy r) :
    (goodPattern a b aa ab bb ba r).2 copy ∈ domainProduct C := by
  fin_cases r <;> fin_cases copy
  all_goals first | exact haa | exact hbb | exact False.elim (hc rfl)

theorem goodPattern_projected_mem {B : Set D} (C : ∀ y, Set (A y))
    {a b : D} (ha : a ∈ B) (hb : b ∈ B) {aa bb : ∀ y, A y}
    (haa : aa ∈ domainProduct C) (hbb : bb ∈ domainProduct C) (ab ba : ∀ y, A y)
    (r : Fin 3) (copy : Fin 4) (hc : copy ≠ badCopy r) (z : Option Y) :
    projected (goodPattern a b aa ab bb ba r) copy z ∈ bodyDomains B C z := by
  cases z with
  | none =>
      change (if copy.val < 2 then (goodPattern a b aa ab bb ba r).1 1
        else (goodPattern a b aa ab bb ba r).1 2) ∈ B
      split_ifs
      · exact goodPattern_endpoint_mem ha hb aa ab bb ba r 1
      · exact goodPattern_endpoint_mem ha hb aa ab bb ba r 2
  | some y => exact goodPattern_internal_mem C a b haa hbb ab ba r copy hc y

theorem two_class_fibers_nonempty
    {w : (Fin k → D) → D} {v : ∀ y, (Fin k → A y) → A y}
    {R : D → D → (∀ y, A y) → Prop} {B : Set D} (C : ∀ y, Set (A y))
    (hmin : ∀ z, IsMinimalNonemptySubuniverseOf
      (IsPCSubuniverse (bodyOperations w v z)) (bodyDomains B C z))
    {a b : D} {aa ab bb ba : ∀ y, A y} (ha : a ∈ B) (hb : b ∈ B)
    (haaC : aa ∈ domainProduct C) (hbbC : bb ∈ domainProduct C)
    (haa : R a a aa) (hab : R a b ab) (hbb : R b b bb) (hba : R b a ba)
    (p q : Fin 4) (z z' : Option Y)
    (c : OperationCongruence (bodyOperations w v z)) (hc : IsPCCongruence c)
    (c' : OperationCongruence (bodyOperations w v z')) (hc' : IsPCCongruence c') :
    ∃ s ∈ gadget R B a b,
      c.quotientHom (projected s p z) = c.quotientHom (bodyTuple a aa z) ∧
      c'.quotientHom (projected s q z') = c'.quotientHom (bodyTuple a aa z') := by
  obtain ⟨r, hrp, hrq⟩ := badCopy_avoiding p q
  have hbase (t : Option Y) : bodyTuple a aa t ∈ bodyDomains B C t := by
    cases t with
    | none => exact ha
    | some y => exact haaC y
  refine ⟨goodPattern a b aa ab bb ba r, goodPattern_mem ha hb haa hab hbb hba r, ?_, ?_⟩
  · exact Quotient.sound (minimal_pc_related_in_every_pc_congruence (hmin z) c hc
      (goodPattern_projected_mem C ha hb haaC hbbC ab ba r p hrp.symm z) (hbase z))
  · exact Quotient.sound (minimal_pc_related_in_every_pc_congruence (hmin z') c' hc'
      (goodPattern_projected_mem C ha hb haaC hbbC ab ba r q hrq.symm z') (hbase z'))

end ImpDichotomy.CSP.AlgebraicReductions.PCLink
