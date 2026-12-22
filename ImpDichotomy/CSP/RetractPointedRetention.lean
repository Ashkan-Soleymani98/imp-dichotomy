import ImpDichotomy.CSP.ClassPointedRetention
import ImpDichotomy.CSP.RetractPolynomialTerms
import ImpDichotomy.CSP.BridgeTermReducts

/-!
# The pointed identity forced by an actual class bridge

Class certificates and bridge matching discharge the retention condition
in the minimum-retract argument.  The remaining input is a concrete
closed class with a left-projection noncongruence pair; no pointed-map
injectivity, surjectivity, retained-difference premise, or prime
certificate is supplied.
-/

namespace ImpDichotomy.CSP.Relations

open Algebra

variable {D : Type} {k r : ℕ} {w : (Fin k → D) → D} {h : D → D}

theorem carriesDifference_lift {σ δ : Set (D × D)}
    {δ' : Set ((Set.range h) × (Set.range h))}
    (hid : ∀ a, h (h a) = h a) (hδ : δ' ⊆ restrictedPairRelation (Set.range h) δ)
    {g : Set.range h → Set.range h}
    (hdiff : CarriesDifference (restrictedPairRelation (Set.range h) σ) δ' g) :
    CarriesDifference σ δ (fun x => (g (retractLift h x)).val) := by
  obtain ⟨a, b, ⟨x, hx⟩, ⟨y, hy⟩, hab, hnot⟩ := hdiff
  have hfix (z : Set.range h) : retractLift h z.val = z :=
    Subtype.ext (fixed_of_mem_range hid z.property)
  refine ⟨a.val, b.val, ⟨x.val, ?_⟩, ⟨y.val, ?_⟩, hδ hab, hnot⟩
  · change (g (retractLift h x.val)).val = a.val
    rw [hfix]
    exact congrArg Subtype.val hx
  · change (g (retractLift h y.val)).val = b.val
    rw [hfix]
    exact congrArg Subtype.val hy

theorem retractBridge_rightProjection_subset (B : Set ((D × D) × (D × D))) (h : D → D) :
    Prod.snd '' retractBridge B h ⊆ restrictedPairRelation (Set.range h) (Prod.snd '' B) := by
  intro q hq
  obtain ⟨p, hp⟩ := mem_rightProjection_iff.mp hq
  exact mem_rightProjection_iff.mpr ⟨(p.1.val, p.2.val), hp⟩

/-- The exact local identity used in the proof of 8.18, with map retention
proved from the actual bridge and a concrete class witness. -/
theorem minimal_retract_pointed_eq_of_class [Finite D]
    {c d : OperationCongruence w} {B : Set ((D × D) × (D × D))}
    (hB : IsBridge c d B) (href : BridgeReflexive B)
    (hdiag : congruencePairs d ⊆ bridgeDiagonal B)
    (hpoly : IsUnaryPolynomial w h) (hid : ∀ a, h (h a) = h a)
    (hdifference : CarriesDifference (congruencePairs d) (Prod.snd '' B) h)
    (hmin : ∀ g : D → D, IsUnaryPolynomial w g → (∀ a, g (g a) = g a) →
      CarriesDifference (congruencePairs d) (Prod.snd '' B) g →
        (Set.range h).ncard ≤ (Set.range g).ncard)
    (term : AlgebraTerm k (Fin r)) (hr : 2 ≤ r)
    (ht : IsSpecialWeakNearUnanimity (term.eval (polynomialRetractOperation w h)))
    {A : Set (Set.range h)}
    (hA : IsSubuniverse (term.eval (polynomialRetractOperation w h)) A)
    (hclass : ∀ a b : A, d.setoid.r a.val.val b.val.val)
    (hdiff : ∃ a b : A, (a.val, b.val) ∈ Prod.fst '' retractBridge B h ∧
      ¬c.setoid.r a.val.val b.val.val)
    (i : Fin r) (base : Set.range h) (hbase : ∃ a : A, d.setoid.r a.val.val base.val)
    (a : Set.range h) :
    pointed (term.eval (polynomialRetractOperation w h)) i base a = a := by
  have hret := hB.retract href hpoly hid hdifference
  have hterm := hret.term term
  have hrefRet : BridgeReflexive (retractBridge B h) := retractBridge_reflexive href h
  have hdiagRet : congruencePairs
      (termCongruence (polynomialRetractCongruence hpoly d) term) ⊆
      bridgeDiagonal (retractBridge B h) := by
    rintro ⟨x, y⟩ hxy
    exact hdiag (show (x.val, y.val) ∈ congruencePairs d from hxy)
  have hretains := hterm.pointed_carries_right_difference ht hr hrefRet hdiagRet
    hA hclass hdiff i base hbase
  have hlift := carriesDifference_lift (σ := congruencePairs d) (δ := Prod.snd '' B)
    hid (retractBridge_rightProjection_subset B h) hretains
  exact minimal_retract_pointed_eq hpoly hid hmin term ht i base hlift a

end ImpDichotomy.CSP.Relations
