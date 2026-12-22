import ImpDichotomy.Algebra.CyclicProperFork

/-!
# Induction on products of minimal absorbers

Barto--Kozik Claim 4.12. Splitting off the last coordinate turns the prefix
algebra into the extension relation. Proposition 2.15(iii) supplies minimality,
and a homomorphic image puts the coordinates back together.
-/

namespace ImpDichotomy.CyclicProductInduction

open Algebra CyclicCriterion CyclicLifting CyclicProjections CyclicProperFork

variable {D : Type} {k p : ℕ}

theorem snoc_prefixTuple (n : ℕ) (a : ZMod p → D) :
    Fin.snoc (prefixTuple n a) (a (n : ZMod p)) = prefixTuple (n + 1) a := by
  funext i
  refine Fin.lastCases ?_ (fun j => ?_) i
  · simp only [Fin.snoc_last, prefixTuple, Fin.val_last]
  · simp only [Fin.snoc_castSucc, prefixTuple, Fin.coe_castSucc]

def joinHom {t : (Fin k → D) → D} {R : Set (ZMod p → D)}
    (hclosed : ClosedUnder t R) (n : ℕ) :
    OperationHom (productOperation (restrictedOperation (prefixSet_isSubuniverse hclosed n)) t)
      (powerOperation (X := Fin (n + 1)) t) where
  toFun a := Fin.snoc a.1.val a.2
  map_operation a := by
    funext i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simp only [Fin.snoc_last, productOperation, powerOperation]
    · simp only [Fin.snoc_castSucc, productOperation, restrictedOperation_val, powerOperation]

theorem joinHom_extension_image {t : (Fin k → D) → D} {R : Set (ZMod p → D)}
    (hclosed : ClosedUnder t R) (n : ℕ) :
    joinHom hclosed n '' extensionRelation R n = prefixSet R (n + 1) := by
  apply Set.Subset.antisymm
  · rintro a ⟨ab, ⟨v, hv, hvprefix, hvn⟩, rfl⟩
    refine ⟨v, hv, ?_⟩
    change prefixTuple (n + 1) v = Fin.snoc ab.1.val ab.2
    rw [← hvprefix, ← hvn, snoc_prefixTuple]
  · rintro a ⟨v, hv, rfl⟩
    refine ⟨(⟨prefixTuple n v, v, hv, rfl⟩, v (n : ZMod p)),
      ⟨v, hv, rfl, rfl⟩, ?_⟩
    exact snoc_prefixTuple n v

theorem joinHom_product_image {t : (Fin k → D) → D} {R : Set (ZMod p → D)}
    (hclosed : ClosedUnder t R) (n : ℕ) (sets : Fin (n + 1) → Set D)
    (hin : productSubset (fun i : Fin n => sets i.castSucc) ⊆ prefixSet R n) :
    joinHom hclosed n ''
      (subtypeSubset (prefixSet R n) (productSubset (fun i : Fin n => sets i.castSucc)) ×ˢ
        sets (Fin.last n)) = productSubset sets := by
  apply Set.Subset.antisymm
  · rintro a ⟨ab, hab, rfl⟩
    intro i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simpa only [joinHom, Fin.snoc_last] using hab.2
    · simpa only [joinHom, Fin.snoc_castSucc] using hab.1 j
  · intro a ha
    have hainit : Fin.init a ∈ productSubset (fun i : Fin n => sets i.castSucc) :=
      fun i => ha i.castSucc
    refine ⟨(⟨Fin.init a, hin hainit⟩, a (Fin.last n)), ⟨hainit, ha (Fin.last n)⟩, ?_⟩
    exact Fin.snoc_init_self a

/-- Claim 4.12: once the extension relation is linked, product minimality
passes from `n` coordinates to `n+1` coordinates. -/
theorem minimalProductProperty_succ [Fintype D]
    {t : (Fin k → D) → D} (hk : 0 < k) (ht : IsTaylor t)
    {R : Set (ZMod p → D)} (hshift : TranslationInvariant R) (hclosed : ClosedUnder t R)
    (hfull : coordinateProjection R 0 = Set.univ)
    (n : ℕ) (hP2 : MinimalProductProperty t R n)
    (hlinked : IsLinked (extensionRelation R n)) : MinimalProductProperty t R (n + 1) := by
  classical
  intro sets hsets hinter
  obtain ⟨a, ⟨v, hv, hva⟩, ha⟩ := hinter
  have hinit : prefixTuple n v = Fin.init a := by
    funext i
    exact congrFun hva i.castSucc
  have hlast : v (n : ZMod p) = a (Fin.last n) := congrFun hva (Fin.last n)
  have hinRn : Fin.init a ∈ prefixSet R n := ⟨v, hv, hinit⟩
  have hM : IsMinimalAbsorbing (powerOperation t) (prefixSet R n)
      (productSubset (fun i : Fin n => sets i.castSucc)) :=
    hP2 _ (fun i => hsets i.castSucc) ⟨Fin.init a, hinRn, fun i => ha i.castSucc⟩
  have hMsubtype := IsMinimalAbsorbing.subtype (prefixSet_isSubuniverse hclosed n) hM
  have htPrefix := isTaylor_restrictedOperation (prefixSet_isSubuniverse hclosed n)
    (powerOperation_isTaylor (X := Fin n) ht)
  have hne : ∃ x ∈ subtypeSubset (prefixSet R n)
      (productSubset (fun i : Fin n => sets i.castSucc)),
      ∃ b ∈ sets (Fin.last n), (x, b) ∈ extensionRelation R n :=
    ⟨⟨Fin.init a, hinRn⟩, (fun i => ha i.castSucc), a (Fin.last n), ha (Fin.last n),
      v, hv, hinit, hlast⟩
  have hprod := IsMinimalAbsorbing.prod_in_linked htPrefix.1 ht.1
    (AlgebraTerm.node (fun i => AlgebraTerm.var i)) hk htPrefix
    (extensionRelation_compatible hclosed n) (extensionRelation_subdirect hshift hfull n)
    hlinked hMsubtype (hsets (Fin.last n)) hne
  have himage := (joinHom hclosed n).minimalAbsorbing_image hprod
  rwa [joinHom_extension_image, joinHom_product_image hclosed n sets hM.absorbs.subset] at himage

end ImpDichotomy.CyclicProductInduction
