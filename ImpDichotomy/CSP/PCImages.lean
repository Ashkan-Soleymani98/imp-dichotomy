import ImpDichotomy.CSP.PCProjection

/-!
# PC images under onto maps into an obstruction-free algebra

Apply the proved restricted-projection theorem to the actual binary graph
of the homomorphism. The graph has two explicitly different coordinate
carriers. Nonempty PC images retain actual PC class presentations; empty
images are an explicit alternative.
-/

namespace ImpDichotomy.CSP.AlgebraicReductions

open Algebra Relations

variable {D E : Type} {r : ℕ}

namespace PCHomImage

def Carrier (D E : Type) : Bool → Type
  | false => E
  | true => D

def operation (wD : (Fin r → D) → D) (wE : (Fin r → E) → E) :
    (b : Bool) → (Fin r → Carrier D E b) → Carrier D E b
  | false => wE
  | true => wD

def row (e : E) (d : D) : (b : Bool) → Carrier D E b
  | false => e
  | true => d

def relation {wD : (Fin r → D) → D} {wE : (Fin r → E) → E} (h : OperationHom wD wE) :
    Set ((b : Bool) → Carrier D E b) := {a | a false = h (a true)}

theorem relation_closed {wD : (Fin r → D) → D} {wE : (Fin r → E) → E}
    (h : OperationHom wD wE) :
    IsSubuniverse (Relations.productOperation (operation wD wE)) (relation h) := by
  intro a ha
  change wE (fun i => a i false) = h (wD (fun i => a i true))
  rw [h.map_operation]
  exact congrArg wE (funext ha)

theorem relation_subdirect {wD : (Fin r → D) → D} {wE : (Fin r → E) → E}
    (h : OperationHom wD wE) (hsurj : Function.Surjective h) : IsSubdirectRelation (relation h) := by
  intro b a
  cases b with
  | false =>
      obtain ⟨d, hd⟩ := hsurj a
      exact ⟨row a d, hd.symm, rfl⟩
  | true => exact ⟨row (h a) a, rfl, rfl⟩

def restrictions (C : Set D) : (b : Bool) → Set (Carrier D E b)
  | false => Set.univ
  | true => C

end PCHomImage

theorem IsPCSubuniverse.image_of_surjective_into_noObstructions [Fintype D] [Fintype E]
    {wD : (Fin r → D) → D} {wE : (Fin r → E) → E}
    (h : OperationHom wD wE) (hsurj : Function.Surjective h)
    (hw : IsSpecialWeakNearUnanimity wD)
    (hno : NoProperBinaryAbsorber wE) (hnc : NoProperCenter wE)
    {C : Set D} (hC : IsPCSubuniverse wD C) (hne : C.Nonempty) :
    IsPCSubuniverse wE (h '' C) := by
  classical
  letI (b : Bool) : Fintype (PCHomImage.Carrier D E b) := by
    cases b
    · exact inferInstanceAs (Fintype E)
    · exact inferInstanceAs (Fintype D)
  have hw' (b : Bool) : IsSpecialWeakNearUnanimity (PCHomImage.operation wD wE b) := by
    cases b
    · exact h.specialWnu_of_surjective hsurj hw
    · exact hw
  have hC' (b : Bool) : IsPCSubuniverse (PCHomImage.operation wD wE b) (PCHomImage.restrictions (E := E) C b) := by
    cases b
    · exact .univ
    · exact hC
  have hprojNe : (restrictedCoordinateProjection (PCHomImage.restrictions (E := E) C)
      (PCHomImage.relation h) false).Nonempty := by
    obtain ⟨d, hd⟩ := hne
    refine ⟨h d, PCHomImage.row (h d) d, rfl, ?_, rfl⟩
    intro b
    cases b
    · exact Set.mem_univ _
    · exact hd
  have hproj := pc_nonempty_restricted_projection_isPC (PCHomImage.operation wD wE) hw'
    (PCHomImage.restrictions (E := E) C) hC' (PCHomImage.relation_closed h)
    (PCHomImage.relation_subdirect h hsurj) false hno hnc hprojNe
  have heq : restrictedCoordinateProjection (PCHomImage.restrictions (E := E) C)
      (PCHomImage.relation h) false = h '' C := by
    ext e
    constructor
    · rintro ⟨a, ha, haC, hae⟩
      exact ⟨a true, haC true, ha.symm.trans hae⟩
    · rintro ⟨d, hd, hde⟩
      refine ⟨PCHomImage.row e d, hde.symm, ?_, rfl⟩
      intro b
      cases b
      · exact Set.mem_univ _
      · exact hd
  exact heq ▸ hproj

theorem IsPCSubuniverse.eq_univ_or_singleton_of_simple
    {w : (Fin r → D) → D} (hsimple : IsSimple w) {C : Set D}
    (hC : IsPCSubuniverse w C) (hne : C.Nonempty) : C = Set.univ ∨ ∃ a : D, C = {a} := by
  classical
  obtain ⟨n, c, a, _, hmem⟩ := hC.exists_congruence_presentation
  obtain ⟨d₀, hd₀⟩ := hne
  by_cases hall : ∀ i, ∀ x y, (c i).setoid.r x y
  · left
    apply Set.eq_univ_of_forall
    intro d
    exact (hmem d).mpr (fun i => hall i (a i) d)
  · push_neg at hall
    obtain ⟨i, x, y, hxy⟩ := hall
    rcases hsimple (c i) with heq | hfull
    · right
      refine ⟨d₀, ?_⟩
      ext d
      constructor
      · intro hd
        have h₁ : a i = d := (heq (a i) d).mp ((hmem d).mp hd i)
        have h₂ : a i = d₀ := (heq (a i) d₀).mp ((hmem d₀).mp hd₀ i)
        exact Set.mem_singleton_iff.mpr (h₁.symm.trans h₂)
      · intro hd
        exact (Set.mem_singleton_iff.mp hd).symm ▸ hd₀
    · exact (hxy (hfull x y)).elim

end ImpDichotomy.CSP.AlgebraicReductions
