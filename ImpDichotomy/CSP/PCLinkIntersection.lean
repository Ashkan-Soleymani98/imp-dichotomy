import ImpDichotomy.CSP.PCLinkClassFibers
import ImpDichotomy.CSP.PCLinkGoodPatterns
import ImpDichotomy.CSP.CentralPCHelly
import ImpDichotomy.CSP.BipartiteNonlinearLinks

/-!
# The finite actual PC-class intersection of source8.8

ALL actual PC congruences of ALL four copy coordinates are used.  Their
prescribed fibers in the actual gadget solution algebra are proved PC,
and three concrete solutions prove pairwise feasibility.  The proved PC
Helly theorem yields simultaneous feasibility.  Minimal-domain kernel
classes turn those quotient equalities into actual reduced-domain
membership, giving the desired actual reduced linkage.
-/

namespace ImpDichotomy.CSP.AlgebraicReductions.PCLink

open Algebra Relations ScopedInstance

variable {D Y : Type} {A : Y → Type} {k : ℕ}

abbrev ClassIndex (w : (Fin k → D) → D) (v : ∀ y, (Fin k → A y) → A y) :=
  Σ _copy : Fin 4, Σ z : Option Y, {c : OperationCongruence (bodyOperations w v z) // IsPCCongruence c}

instance classIndexFinite [Finite D] [Finite Y] [∀ y, Finite (A y)]
    (w : (Fin k → D) → D) (v : ∀ y, (Fin k → A y) → A y) : Finite (ClassIndex w v) := by
  unfold ClassIndex
  infer_instance

def classFiber {w : (Fin k → D) → D} {v : ∀ y, (Fin k → A y) → A y}
    (R : D → D → (∀ y, A y) → Prop) (B : Set D) (a b : D) (aa : ∀ y, A y)
    (p : ClassIndex w v) : Set (gadget R B a b) :=
  {s | p.2.2.val.quotientHom (projected s.val p.1 p.2.1) =
    p.2.2.val.quotientHom (bodyTuple a aa p.2.1)}

set_option maxHeartbeats 1000000 in
theorem exists_reduced_gadget [Finite D] [Fintype Y] [∀ y, Finite (A y)]
    {w : (Fin k → D) → D} {v : ∀ y, (Fin k → A y) → A y}
    (hw : IsSpecialWeakNearUnanimity w) (hv : ∀ y, IsSpecialWeakNearUnanimity (v y))
    (hk : 2 ≤ k) (hnc : NoProperCenter w)
    {B : Set D} (C : ∀ y, Set (A y))
    (hmin : ∀ z, IsMinimalNonemptySubuniverseOf
      (IsPCSubuniverse (bodyOperations w v z)) (bodyDomains B C z))
    {R : D → D → (∀ y, A y) → Prop}
    (hR : ∀ a b t, (∀ q, R (a q) (b q) (t q)) → R (w a) (w b) (Relations.productOperation v t))
    (hleft : ∀ a, ∃ b t, R a b t)
    (hbody : ∀ z, ∀ d : BodyCarrier D A z, ∃ a b t, R a b t ∧ bodyTuple b t z = d)
    {a b : D} (ha : a ∈ B) (hb : b ∈ B) {aa ab bb ba : ∀ y, A y}
    (haaC : aa ∈ domainProduct C) (hbbC : bb ∈ domainProduct C)
    (haa : R a a aa) (hab : R a b ab) (hbb : R b b bb) (hba : R b a ba) :
    ∃ s ∈ gadget R B a b, ∀ copy z, projected s copy z ∈ bodyDomains B C z := by
  classical
  have hB : IsMinimalNonemptySubuniverseOf (IsPCSubuniverse w) B := hmin none
  let hclosed := closed hw.1.1 (hB.2.1.closed hw.1.1) hR a b
  letI : Fintype (gadget R B a b) := Fintype.ofFinite _
  letI : Nonempty (gadget R B a b) := ⟨⟨allA a aa ba, allA_mem ha haa hba⟩⟩
  letI : Fintype (ClassIndex w v) := Fintype.ofFinite _
  let fibers : ClassIndex w v → Set (gadget R B a b) := classFiber R B a b aa
  have hfiber (p : ClassIndex w v) :
      HasStructuralType .pc (restrictedOperation hclosed) (fibers p) :=
    every_class_fiber_isPC hw hv hnc hB hR hleft p.2.1 (hbody p.2.1)
      ha hb haa hab hbb p.1 p.2.2.val p.2.2.property
  have hpair (p q : ClassIndex w v) : (fibers p ∩ fibers q).Nonempty := by
    obtain ⟨s, hs, hp, hq⟩ := two_class_fibers_nonempty C hmin ha hb haaC hbbC haa hab hbb hba
      p.1 q.1 p.2.1 q.2.1 p.2.2.val p.2.2.property q.2.2.val q.2.2.property
    exact ⟨⟨s, hs⟩, hp, hq⟩
  have hspecial : IsSpecialWeakNearUnanimity (restrictedOperation hclosed) :=
    restrictedOperation_isSpecialWeakNearUnanimity hclosed
      (operation_special hw (productOperation_special v hv))
  obtain ⟨s, hs⟩ := central_pc_family_nonempty_of_pairwise hspecial hk
    (kind := .pc) (by decide) (by decide) fibers hfiber hpair
  refine ⟨s.val, s.property, ?_⟩
  intro copy z
  have hbase : bodyTuple a aa z ∈ bodyDomains B C z := by
    cases z with
    | none => exact ha
    | some y => exact haaC y
  rw [minimal_pc_is_pcKernel_class (hmin z) hbase]
  intro c hc
  have heq := hs ⟨copy, z, ⟨c, hc⟩⟩
  exact c.setoid.symm (Quotient.exact heq)

theorem reflexive_pc_pairLinked [Finite D] [Fintype Y] [∀ y, Finite (A y)]
    {w : (Fin k → D) → D} {v : ∀ y, (Fin k → A y) → A y}
    (hw : IsSpecialWeakNearUnanimity w) (hv : ∀ y, IsSpecialWeakNearUnanimity (v y))
    (hk : 2 ≤ k) (hnc : NoProperCenter w)
    {B : Set D} (C : ∀ y, Set (A y))
    (hmin : ∀ z, IsMinimalNonemptySubuniverseOf
      (IsPCSubuniverse (bodyOperations w v z)) (bodyDomains B C z))
    {R : D → D → (∀ y, A y) → Prop}
    (hR : ∀ a b t, (∀ q, R (a q) (b q) (t q)) → R (w a) (w b) (Relations.productOperation v t))
    (hleft : ∀ a, ∃ b t, R a b t)
    (hbody : ∀ z, ∀ d : BodyCarrier D A z, ∃ a b t, R a b t ∧ bodyTuple b t z = d)
    {a b : D} (ha : a ∈ B) (hb : b ∈ B)
    (haa : ∃ t ∈ domainProduct C, R a a t) (hbb : ∃ t ∈ domainProduct C, R b b t)
    (hab : ∃ t, R a b t) (hba : ∃ t, R b a t) :
    PairLinked (reducedProjection R B B (domainProduct C)) a b := by
  obtain ⟨aa, haaC, haa⟩ := haa
  obtain ⟨bb, hbbC, hbb⟩ := hbb
  obtain ⟨ab, hab⟩ := hab
  obtain ⟨ba, hba⟩ := hba
  obtain ⟨s, hs, hdomains⟩ := exists_reduced_gadget hw hv hk hnc C hmin hR hleft hbody ha hb
    haaC hbbC haa hab hbb hba
  have hnear : s.1 1 ∈ B := hdomains 0 none
  have hfar : s.1 2 ∈ B := hdomains 2 none
  have hgood (copy : Fin 4) : s.2 copy ∈ domainProduct C :=
    fun y => hdomains copy (some y)
  have hstep₁ : ∃ e, (a, e) ∈ reducedProjection R B B (domainProduct C) ∧
      (s.1 0, e) ∈ reducedProjection R B B (domainProduct C) :=
    ⟨s.1 1, ⟨ha, hnear, s.2 0, hgood 0, hs.2.1⟩,
      ⟨hs.1, hnear, s.2 1, hgood 1, hs.2.2.1⟩⟩
  have hstep₂ : ∃ e, (s.1 0, e) ∈ reducedProjection R B B (domainProduct C) ∧
      (b, e) ∈ reducedProjection R B B (domainProduct C) :=
    ⟨s.1 2, ⟨hs.1, hfar, s.2 2, hgood 2, hs.2.2.2.1⟩,
      ⟨hb, hfar, s.2 3, hgood 3, hs.2.2.2.2⟩⟩
  exact ⟨b, (Relation.ReflTransGen.single hstep₁).tail hstep₂, hb, hb, bb, hbbC, hbb⟩

end ImpDichotomy.CSP.AlgebraicReductions.PCLink
