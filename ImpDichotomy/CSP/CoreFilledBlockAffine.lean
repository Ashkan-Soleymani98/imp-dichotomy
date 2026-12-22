import ImpDichotomy.CSP.CoreFilledBlocks

/-!
# Actual affine groups on the full filled-hull core blocks

The carrier is the literal coordinate image of the filled component,
which may be larger than a key-hull component. The checked Cartesian
component theorem provides all proper projections; deletion-hull repairs
provide actual completions in the same component. Global coordinate
uniqueness makes these unique. Thus the actual restricted relation is
strongly rich, and the proved heterogeneous WNU theorem supplies the
group, preserved parallelogram and exact sum-equation coordinates.
-/

namespace ImpDichotomy.CSP.Relations.CoordinateBlocks

open Algebra KeyRetracts
open scoped BigOperators

variable {I : Type} {A : I → Type} [DecidableEq I]

abbrev FilledBlockCarrier (R : Set (∀ i,A i)) (seed : ∀ i,A i) (i : I) :=
  ↥(coordinateImage (deletionHull R) seed i)

def filledBlockEmbed {R : Set (∀ i,A i)} {seed : ∀ i,A i}
    (a : ∀ i,FilledBlockCarrier R seed i) : ∀ i,A i := fun i => (a i).val

def filledBlockRelation (R : Set (∀ i,A i)) (seed : ∀ i,A i) :
    Set (∀ i,FilledBlockCarrier R seed i) := filledBlockEmbed ⁻¹' R

theorem filledBlockEmbed_update {R : Set (∀ i,A i)} {seed : ∀ i,A i}
    (a : ∀ i,FilledBlockCarrier R seed i) (i : I) (b : FilledBlockCarrier R seed i) :
    filledBlockEmbed (Function.update a i b)=Function.update (filledBlockEmbed a) i b.val := by
  funext j
  by_cases hji : j=i
  · subst j
    simp only [filledBlockEmbed,Function.update_self]
  · simp only [filledBlockEmbed,Function.update_of_ne hji]

theorem filledBlock_stronglyRich {R : Set (∀ i,A i)} (seed : ∀ i,A i) (hseed : seed∈deletionHull R)
    (hcartesian : {a | Reaches (deletionHull R) seed a}=
      {a | ∀ i,a i∈coordinateImage (deletionHull R) seed i})
    (hunique : ∀ i,∀ a ∈ R,∀ b ∈ R,(∀ l,l≠i → a l=b l) → a i=b i) :
    StronglyRich (filledBlockRelation R seed) := by
  intro a i
  have hapath : Reaches (deletionHull R) seed (filledBlockEmbed a) := by
    apply (Eq.to_iff (congrArg (fun Q => filledBlockEmbed a∈Q) hcartesian)).mpr
    exact fun j => (a j).property
  have haHull := reaches_mem hseed hapath
  obtain ⟨b,hb⟩ := (mem_deletionCylinder_iff (filledBlockEmbed a) i).mp (Set.mem_iInter.mp haHull i)
  have hbHull : Function.update (filledBlockEmbed a) i b∈deletionHull R := subset_deletionHull R hb
  have hbpath := hapath.tail ⟨haHull,hbHull,i,b,rfl⟩
  let b' : FilledBlockCarrier R seed i := ⟨b,⟨Function.update (filledBlockEmbed a) i b,hbpath,Function.update_self _ _ _⟩⟩
  refine ⟨b',?_,?_⟩
  · change filledBlockEmbed (Function.update a i b')∈R
    rw [filledBlockEmbed_update]
    exact hb
  · intro c hc
    change filledBlockEmbed (Function.update a i c)∈R at hc
    rw [filledBlockEmbed_update] at hc
    apply Subtype.ext
    have h := hunique i _ hc _ hb (fun j hji => by simp only [Function.update_of_ne hji])
    simpa only [Function.update_self] using h

def filledBlockOperation {k : ℕ} (w : ∀ i,(Fin k → A i) → A i)
    {R : Set (∀ i,A i)} (hR : IsSubuniverse (productOperation w) R)
    (hw : ∀ i,IsIdempotent (w i)) (seed : ∀ i,A i) (hseed : seed∈deletionHull R) (i : I) :
    (Fin k → FilledBlockCarrier R seed i) → FilledBlockCarrier R seed i :=
  restrictedOperation (coordinateImage_closed w (deletionHull_closed w hR) hw seed hseed i)

theorem filledBlockRelation_closed {k : ℕ} (w : ∀ i,(Fin k → A i) → A i)
    {R : Set (∀ i,A i)} (hR : IsSubuniverse (productOperation w) R)
    (hw : ∀ i,IsIdempotent (w i)) (seed : ∀ i,A i) (hseed : seed∈deletionHull R) :
    IsSubuniverse (productOperation (filledBlockOperation w hR hw seed hseed)) (filledBlockRelation R seed) := by
  intro rows hrows
  exact hR (fun j => filledBlockEmbed (rows j)) hrows

theorem filledBlockOperation_wnu {k : ℕ} (w : ∀ i,(Fin k → A i) → A i)
    {R : Set (∀ i,A i)} (hR : IsSubuniverse (productOperation w) R)
    (hw : ∀ i,IsWeakNearUnanimity (w i)) (seed : ∀ i,A i) (hseed : seed∈deletionHull R) :
    ∀ i,IsWeakNearUnanimity (filledBlockOperation w hR (fun j => (hw j).1) seed hseed i) := by
  intro i
  exact restrictedOperation_isWeakNearUnanimity
    (coordinateImage_closed w (deletionHull_closed w hR) (fun j => (hw j).1) seed hseed i) (hw i)

theorem core_filled_block_affine_representation
    {n k : ℕ} {A : Fin n → Type} [∀ i,Finite (A i)]
    {R : Set (∀ i,A i)} {α : ∀ i,A i} (C : VectorRetraction R α)
    (w : ∀ i,(Fin k → A i) → A i) (hw : ∀ i,IsWeakNearUnanimity (w i))
    (hk : 3≤k) (hn : 3≤n) (hR : IsSubuniverse (productOperation w) R)
    (hα : IsKeyTuple R α) (hαessential : IsEssentialTuple R α)
    (hunique : ∀ i,∀ a ∈ R,∀ b ∈ R,(∀ l,l≠i → a l=b l) → a i=b i)
    {seed : ∀ i,Carrier C i} (hseed : IsKeyTuple (relation C) seed) (ref : Fin n) :
    ∃ group : AddCommGroup (FilledBlockCarrier (relation C) seed ref),letI := group;
      ∃ coordinate : ∀ i,FilledBlockCarrier (relation C) seed i ≃ FilledBlockCarrier (relation C) seed ref,
        ∀ a : ∀ i,FilledBlockCarrier (relation C) seed i,
          a∈filledBlockRelation (relation C) seed ↔ (∑ i,coordinate i (a i))=0 := by
  have hno : NoDummy (relation C) :=
    (isEssential_iff_exists_essentialTuple.mpr ⟨project C α,essentialTuple_project C hαessential⟩).noDummy
  have hseedHull : seed∈deletionHull (relation C) :=
    Set.mem_iInter.mpr (fun j => (mem_deletionCylinder_iff seed j).mpr ((hseed.isEssentialTuple hno).2 j))
  let cw := operation C w
  have hcwnu := operation_wnu C w hw
  have hclosed := relation_closed C w hR
  let bw := filledBlockOperation cw hclosed (fun j => (hcwnu j).1) seed hseedHull
  have hbw := filledBlockOperation_wnu cw hclosed hcwnu seed hseedHull
  have hbclosed := filledBlockRelation_closed cw hclosed (fun j => (hcwnu j).1) seed hseedHull
  have hrich := filledBlock_stronglyRich seed hseedHull
    (core_filled_component_eq_product C w hw hk hn hR hα hαessential hunique hseed)
    (fun i a ha b hb hab => relation_unique_completion C hunique i ha hb hab)
  let base : ∀ j,FilledBlockCarrier (relation C) seed j :=
    fun j => ⟨seed j,⟨seed,Relation.ReflTransGen.refl,rfl⟩⟩
  obtain ⟨group,_hpara,coordinate,heq⟩ := heterogeneous_stronglyRich_wnu_affine_representation
    bw hbw hk hn hrich hbclosed base ref
  exact ⟨group,coordinate,heq⟩

end ImpDichotomy.CSP.Relations.CoordinateBlocks
