import ImpDichotomy.CSP.PartialCoreBlocks

/-!
# Literal three-coordinate sections with the other values fixed

The embedding performs exactly three coordinate updates. Selection,
outside-coordinate readback and update substitution are proved for
the actual heterogeneous coordinate types. A three-repair partial
component supplies the actual unique completions of the restricted
ternary relation, without asserting completions in omitted coordinates.
-/

namespace ImpDichotomy.CSP.Relations.CoordinateBlocks

open Algebra

variable {I : Type} [DecidableEq I] {E : I → Type}

def threeSectionEmbed (e : Fin 3 → I) (base : ∀ q,E q) (a : ∀ r,E (e r)) : ∀ q,E q :=
  Function.update (Function.update (Function.update base (e 0) (a 0)) (e 1) (a 1)) (e 2) (a 2)

theorem threeSectionEmbed_selected (e : Fin 3 → I) (he : Function.Injective e)
    (base : ∀ q,E q) (a : ∀ r,E (e r)) (r : Fin 3) :
    threeSectionEmbed e base a (e r)=a r := by
  have h01 : e 0≠e 1 := fun h => (by decide : (0 : Fin 3)≠1) (he h)
  have h02 : e 0≠e 2 := fun h => (by decide : (0 : Fin 3)≠2) (he h)
  have h12 : e 1≠e 2 := fun h => (by decide : (1 : Fin 3)≠2) (he h)
  fin_cases r
  · change threeSectionEmbed e base a (e 0)=a 0
    rw [threeSectionEmbed,Function.update_of_ne h02,Function.update_of_ne h01,Function.update_self]
  · change threeSectionEmbed e base a (e 1)=a 1
    rw [threeSectionEmbed,Function.update_of_ne h12,Function.update_self]
  · change threeSectionEmbed e base a (e 2)=a 2
    exact Function.update_self _ _ _

theorem threeSectionEmbed_outside (e : Fin 3 → I) (base : ∀ q,E q)
    (a : ∀ r,E (e r)) (q : I) (hq : ∀ r,q≠e r) :
    threeSectionEmbed e base a q=base q := by
  simp only [threeSectionEmbed,Function.update_of_ne (hq 2),Function.update_of_ne (hq 1),
    Function.update_of_ne (hq 0)]

theorem threeSectionEmbed_update (e : Fin 3 → I) (he : Function.Injective e)
    (base : ∀ q,E q) (a : ∀ r,E (e r)) (r : Fin 3) (b : E (e r)) :
    threeSectionEmbed e base (Function.update a r b)=Function.update (threeSectionEmbed e base a) (e r) b := by
  classical
  funext q
  by_cases hq : ∃ t,e t=q
  · obtain ⟨t,rfl⟩ := hq
    rw [threeSectionEmbed_selected e he]
    by_cases htr : t=r
    · subst t
      simp only [Function.update_self]
    · have het : e t≠e r := fun h => htr (he h)
      rw [Function.update_of_ne htr,Function.update_of_ne het,threeSectionEmbed_selected e he]
  · have houtside : ∀ t,q≠e t := by
      intro t h
      exact hq ⟨t,h.symm⟩
    rw [threeSectionEmbed_outside e base _ q houtside,Function.update_of_ne (houtside r),
      threeSectionEmbed_outside e base _ q houtside]

abbrev PartialBlockCarrier (R : Set (∀ i,E i)) (seed : ∀ i,E i) (J : Finset I) (i : I) :=
  ↥(coordinateImage (partialHull R J) seed i)

def threeBlockSection (R : Set (∀ i,E i)) (seed : ∀ i,E i) (J : Finset I) (e : Fin 3 → I) :
    Set (∀ r,PartialBlockCarrier R seed J (e r)) :=
  {a | threeSectionEmbed e seed (fun r => (a r).val)∈R}

theorem threeSectionEmbed_in_partial_component
    {R : Set (∀ i,E i)} (seed : ∀ i,E i) (J : Finset I)
    (hcartesian : {a | Reaches (partialHull R J) seed a}=
      {a | ∀ q,a q∈coordinateImage (partialHull R J) seed q})
    (e : Fin 3 → I) (he : Function.Injective e)
    (a : ∀ r,PartialBlockCarrier R seed J (e r)) :
    Reaches (partialHull R J) seed (threeSectionEmbed e seed (fun r => (a r).val)) := by
  apply (Eq.to_iff (congrArg (fun Q => threeSectionEmbed e seed (fun r => (a r).val)∈Q) hcartesian)).mpr
  intro q
  by_cases hq : ∃ r,e r=q
  · obtain ⟨r,rfl⟩ := hq
    rw [threeSectionEmbed_selected e he]
    exact (a r).property
  · have houtside : ∀ r,q≠e r := by intro r h; exact hq ⟨r,h.symm⟩
    rw [threeSectionEmbed_outside e seed _ q houtside]
    exact ⟨seed,Relation.ReflTransGen.refl,rfl⟩

theorem threeBlockSection_stronglyRich
    {R : Set (∀ i,E i)} (seed : ∀ i,E i) (J : Finset I)
    (hseed : seed∈partialHull R J)
    (hcartesian : {a | Reaches (partialHull R J) seed a}=
      {a | ∀ q,a q∈coordinateImage (partialHull R J) seed q})
    (hunique : ∀ i,∀ a ∈ R,∀ b ∈ R,(∀ q,q≠i → a q=b q) → a i=b i)
    (e : Fin 3 → I) (he : Function.Injective e) (hJ : ∀ r,e r∈J) :
    StronglyRich (threeBlockSection R seed J e) := by
  intro a r
  let raw := threeSectionEmbed e seed (fun t => (a t).val)
  have hpath := threeSectionEmbed_in_partial_component seed J hcartesian e he a
  have hraw : raw∈partialHull R J := reaches_mem hseed hpath
  obtain ⟨b,hb⟩ := (mem_deletionCylinder_iff raw (e r)).mp (hraw (e r) (hJ r))
  have hbpath : Reaches (partialHull R J) seed (Function.update raw (e r) b) :=
    hpath.tail ⟨hraw,subset_partialHull R J hb,e r,b,rfl⟩
  let b' : PartialBlockCarrier R seed J (e r) :=
    ⟨b,⟨Function.update raw (e r) b,hbpath,Function.update_self _ _ _⟩⟩
  have hrawUpdate (c : PartialBlockCarrier R seed J (e r)) :
      threeSectionEmbed e seed (fun t => (Function.update a r c t).val)=Function.update raw (e r) c.val := by
    have hval : (fun t => (Function.update a r c t).val)=
        Function.update (fun t => (a t).val) r c.val := by
      funext t
      by_cases htr : t=r
      · subst t; simp only [Function.update_self]
      · simp only [Function.update_of_ne htr]
    rw [hval]
    exact threeSectionEmbed_update e he seed _ r c.val
  refine ⟨b',?_,?_⟩
  · change threeSectionEmbed e seed (fun t => (Function.update a r b' t).val)∈R
    rw [hrawUpdate]
    exact hb
  · intro c hc
    change threeSectionEmbed e seed (fun t => (Function.update a r c t).val)∈R at hc
    rw [hrawUpdate] at hc
    apply Subtype.ext
    have heq := hunique (e r) _ hc _ hb (fun q hq => by simp only [Function.update_of_ne hq])
    simpa only [Function.update_self] using heq

end ImpDichotomy.CSP.Relations.CoordinateBlocks
