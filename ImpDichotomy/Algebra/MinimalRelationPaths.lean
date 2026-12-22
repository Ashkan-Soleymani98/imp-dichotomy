import ImpDichotomy.Algebra.MinimalTransfer
import ImpDichotomy.Algebra.MinimalPaths

/-!
# Minimal-absorber paths and forks

Transport paths out of absorbing subtype carriers, and detect a fork between
distinct minimal right absorbers. These are the path steps in BK Claim 4.11.
-/

namespace ImpDichotomy.Algebra

variable {D E : Type} {k : ℕ}

theorem minimalConnected_lift_subtypes
    {tD : (Fin k → D) → D} {tE : (Fin k → E) → E}
    {B : Set D} {C : Set E} (hB : Absorbs tD Set.univ B) (hC : Absorbs tE Set.univ C)
    {R : Set (D × E)} {x y : Sum B C}
    (hpath : MinimalConnected (restrictedOperation hB.closed) (restrictedOperation hC.closed)
      (restrictedRelation R B C) x y) :
    MinimalConnected tD tE R (Sum.map Subtype.val Subtype.val x)
      (Sum.map Subtype.val Subtype.val y) := by
  have hleft (a : B) (ha : MinimalVertex (restrictedOperation hB.closed) a) :
      MinimalVertex tD a.val := by
    obtain ⟨F, hF, haF⟩ := ha
    have hFimage := IsMinimalAbsorbing.image_val hB.closed hF
    exact ⟨Subtype.val '' F, IsMinimalAbsorbing.trans hB hFimage, a, haF, rfl⟩
  have hright (b : C) (hb : MinimalVertex (restrictedOperation hC.closed) b) :
      MinimalVertex tE b.val := by
    obtain ⟨F, hF, hbF⟩ := hb
    have hFimage := IsMinimalAbsorbing.image_val hC.closed hF
    exact ⟨Subtype.val '' F, IsMinimalAbsorbing.trans hC hFimage, b, hbF, rfl⟩
  have hmap (a b : Sum B C)
      (hab : MinimalEdge (restrictedOperation hB.closed) (restrictedOperation hC.closed)
        (restrictedRelation R B C) a b) :
      MinimalEdge tD tE R (Sum.map Subtype.val Subtype.val a)
        (Sum.map Subtype.val Subtype.val b) := by
    cases a with
    | inl a =>
      cases b with
      | inl b => exact False.elim hab
      | inr b => exact ⟨hleft a hab.1, hright b hab.2.1, hab.2.2⟩
    | inr a =>
      cases b with
      | inl b => exact ⟨hleft b hab.1, hright a hab.2.1, hab.2.2⟩
      | inr b => exact False.elim hab
  exact Relation.ReflTransGen.lift (p := MinimalEdge tD tE R)
    (Sum.map Subtype.val Subtype.val) hmap hpath

/-- A path through minimal absorbers connecting two different right
absorbers must contain a left vertex with neighbors in different minimal
right absorbers. -/
theorem exists_minimal_fork_of_minimalConnected
    {tD : (Fin k → D) → D} {tE : (Fin k → E) → E} {R : Set (D × E)}
    {U V : Set E} (hU : IsMinimalAbsorbing tE Set.univ U)
    (hV : IsMinimalAbsorbing tE Set.univ V) (hUV : U ≠ V)
    {b c : E} (hb : b ∈ U) (hc : c ∈ V)
    (hpath : MinimalConnected tD tE R (.inr b) (.inr c)) :
    ∃ (W : Set D) (U' V' : Set E), IsMinimalAbsorbing tD Set.univ W ∧
      IsMinimalAbsorbing tE Set.univ U' ∧ IsMinimalAbsorbing tE Set.univ V' ∧
      U' ≠ V' ∧ ∃ w ∈ W, ∃ u ∈ U', ∃ v ∈ V', (w, u) ∈ R ∧ (w, v) ∈ R := by
  classical
  by_contra h
  have huniq (W : Set D) (U' V' : Set E)
      (hW : IsMinimalAbsorbing tD Set.univ W)
      (hU' : IsMinimalAbsorbing tE Set.univ U')
      (hV' : IsMinimalAbsorbing tE Set.univ V')
      (w : D) (hw : w ∈ W) (u : E) (hu : u ∈ U') (v : E) (hv : v ∈ V')
      (hwu : (w, u) ∈ R) (hwv : (w, v) ∈ R) : U' = V' := by
    by_contra hne
    exact h ⟨W, U', V', hW, hU', hV', hne, w, hw, u, hu, v, hv, hwu, hwv⟩
  let Q : Sum D E → Prop
    | .inr z => ∀ C : Set E, IsMinimalAbsorbing tE Set.univ C → z ∈ C → C = U
    | .inl z => ∀ C : Set E, IsMinimalAbsorbing tE Set.univ C →
        ∀ w ∈ C, (z, w) ∈ R → C = U
  have hstart : Q (.inr b) := by
    intro C hC hbC
    exact hC.eq_of_inter_nonempty hU ⟨b, hbC, hb⟩
  have hstep (x y : Sum D E) (hxy : MinimalEdge tD tE R x y) (hx : Q x) : Q y := by
    cases x with
    | inl a =>
      cases y with
      | inl a' => exact False.elim hxy
      | inr b' =>
        intro C hC hbC
        exact hx C hC b' hbC hxy.2.2
    | inr b' =>
      cases y with
      | inr b'' => exact False.elim hxy
      | inl a =>
        obtain ⟨W, hW, ha⟩ := hxy.1
        obtain ⟨B, hB, hbB⟩ := hxy.2.1
        have hBU : B = U := hx B hB hbB
        intro C hC d hd had
        have hBC := huniq W B C hW hB hC a ha b' hbB d hd hxy.2.2 had
        exact hBC.symm.trans hBU
  have hprop (z : Sum D E) (hz : MinimalConnected tD tE R (.inr b) z) : Q z := by
    induction hz with
    | refl => exact hstart
    | tail hxy hyz ih => exact hstep _ _ hyz ih
  have hend := hprop (.inr c) hpath
  exact hUV (hend V hV hc).symm

end ImpDichotomy.Algebra
