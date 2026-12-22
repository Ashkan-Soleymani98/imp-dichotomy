import ImpDichotomy.CSP.RetractPointedRetention
import ImpDichotomy.CSP.RightCoverClassWitnesses

/-!
# Pointed identities on the actual minimum bridge retract

The right-cover pp propagation constructs the required class witness.
The class bridge theorem constructs its prime certificate, and matching
proves map retention.  Minimum polynomial-image cardinality then forces
the pointed map to be the identity.  The final existence theorem also
constructs the minimum retract and the derived special-WNU term, so none
of these intermediate mathematical conclusions is an input premise.
-/

namespace ImpDichotomy.CSP.Relations

open Algebra

variable {D : Type} {k r : ℕ} {w : (Fin k → D) → D} {h : D → D}

theorem minimal_bridge_retract_pointed_eq [Finite D]
    {c d : OperationCongruence w} {B : Set ((D × D) × (D × D))}
    (hB : IsBridge c d B) (href : BridgeReflexive B)
    (hdiag : bridgeDiagonal B = congruencePairs d)
    (hcross : ∀ a₁ a₂ b₁ b₂ : D, ((a₁, a₂), (b₁, b₂)) ∈ B → d.setoid.r a₁ b₂)
    (hleft : Prod.fst '' B ⊆ congruencePairs d)
    (hleast : ∀ δ : Set (D × D), CompatibleRelation w w δ → StableBinary (congruencePairs d) δ →
      congruencePairs d ⊂ δ → Prod.snd '' B ⊆ δ)
    (hpoly : IsUnaryPolynomial w h) (hid : ∀ a, h (h a) = h a)
    (hdifference : CarriesDifference (congruencePairs d) (Prod.snd '' B) h)
    (hmin : ∀ g : D → D, IsUnaryPolynomial w g → (∀ a, g (g a) = g a) →
      CarriesDifference (congruencePairs d) (Prod.snd '' B) g →
        (Set.range h).ncard ≤ (Set.range g).ncard)
    (term : AlgebraTerm k (Fin r)) (hr : 2 ≤ r)
    (ht : IsSpecialWeakNearUnanimity (term.eval (polynomialRetractOperation w h)))
    (base partner : Set.range h) (hpair : (base.val, partner.val) ∈ Prod.snd '' B)
    (hnot : ¬d.setoid.r base.val partner.val) (i : Fin r) (a : Set.range h) :
    pointed (term.eval (polynomialRetractOperation w h)) i base a = a := by
  let dc := termCongruence (polynomialRetractCongruence hpoly d) term
  let A : Set (Set.range h) := {x | d.setoid.r base.val x.val}
  have hA : IsSubuniverse (term.eval (polynomialRetractOperation w h)) A := by
    intro x hx
    have hc := dc.compatible (fun _ => base) x hx
    have heq : term.eval (polynomialRetractOperation w h) (fun _ => base) = base := ht.1.1 base
    rw [heq] at hc
    exact hc
  have hclass : ∀ x y : A, d.setoid.r x.val.val y.val.val :=
    fun x y => d.setoid.trans (d.setoid.symm x.property) y.property
  obtain ⟨a₁, a₂, hproj, ha₁, ha₂, hnotc⟩ :=
    hB.exists_retract_class_left_pair href (fun _ hp => hdiag ▸ hp) hcross hleft hleast
      hpoly hid base partner hpair hnot
  have hdiff : ∃ x y : A, (x.val, y.val) ∈ Prod.fst '' retractBridge B h ∧
      ¬c.setoid.r x.val.val y.val.val := ⟨⟨a₁, ha₁⟩, ⟨a₂, ha₂⟩, hproj, hnotc⟩
  have hbase : ∃ x : A, d.setoid.r x.val.val base.val :=
    ⟨⟨base, d.setoid.refl base.val⟩, d.setoid.refl base.val⟩
  exact minimal_retract_pointed_eq_of_class hB href (fun _ hp => hdiag.symm ▸ hp)
    hpoly hid hdifference hmin term hr ht hA hclass hdiff i base hbase a

/-- Source 8.18's minimum retract and special operation, with their
pointed identities fully derived.  Only the concrete normalized original
bridge and its actual least right-projection property are inputs. -/
theorem exists_minimal_bridge_retract_pointed_identities [Finite D]
    (hw : IsWeakNearUnanimity w) (hk : 3 ≤ k)
    {c d : OperationCongruence w} {B : Set ((D × D) × (D × D))}
    (hB : IsBridge c d B) (href : BridgeReflexive B)
    (hdiag : bridgeDiagonal B = congruencePairs d)
    (hcross : ∀ a₁ a₂ b₁ b₂ : D, ((a₁, a₂), (b₁, b₂)) ∈ B → d.setoid.r a₁ b₂)
    (hleft : Prod.fst '' B ⊆ congruencePairs d)
    (hleast : ∀ δ : Set (D × D), CompatibleRelation w w δ → StableBinary (congruencePairs d) δ →
      congruencePairs d ⊂ δ → Prod.snd '' B ⊆ δ) :
    ∃ h : D → D, IsUnaryPolynomial w h ∧ (∀ a, h (h a) = h a) ∧
      CarriesDifference (congruencePairs d) (Prod.snd '' B) h ∧
      (∀ g : D → D, IsUnaryPolynomial w g → (∀ a, g (g a) = g a) →
        CarriesDifference (congruencePairs d) (Prod.snd '' B) g →
          (Set.range h).ncard ≤ (Set.range g).ncard) ∧
      ∃ r : ℕ, 3 ≤ r ∧ ∃ term : AlgebraTerm k (Fin r),
        IsSpecialWeakNearUnanimity (term.eval (polynomialRetractOperation w h)) ∧
        ∀ base partner : Set.range h, (base.val, partner.val) ∈ Prod.snd '' B →
          ¬d.setoid.r base.val partner.val → ∀ i : Fin r, ∀ a : Set.range h,
            pointed (term.eval (polynomialRetractOperation w h)) i base a = a := by
  obtain ⟨p, hp, hpnot⟩ := Set.exists_of_ssubset hB.right_projection
  obtain ⟨h, hpoly, hid, hdiff, hmin⟩ := exists_minimal_polynomial_retract w
    (congruencePairs d) (Prod.snd '' B) ⟨p, hp, hpnot⟩
  obtain ⟨r, hr, term, ht, _⟩ :=
    exists_special_retract_with_polynomial_pointed hk hw hpoly hid
  refine ⟨h, hpoly, hid, hdiff, hmin, r, hr, term, ht, ?_⟩
  intro base partner hpair hnot i a
  exact minimal_bridge_retract_pointed_eq hB href hdiag hcross hleft hleast hpoly hid hdiff hmin
    term (by omega) ht base partner hpair hnot i a

end ImpDichotomy.CSP.Relations
