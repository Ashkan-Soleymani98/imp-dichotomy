import ImpDichotomy.CSP.CoreFilledBlockAffine
import ImpDichotomy.CSP.EssentialHullMaps

/-!
# Actual key preservers restrict to the key-containing filled block

A key preserver sending one actual block tuple to the seed maps the
entire connected filled component into itself: map the literal hull path
from that tuple to each other tuple. This proves coordinate-image closure
for that particular preserver, without asserting it is an algebra
homomorphism or that the minimum retract preserves other subuniverses.
The actual restricted filled-block relation is therefore a key relation.
-/

namespace ImpDichotomy.CSP.Relations.CoordinateBlocks

open Algebra KeyRetracts

variable {I : Type} {A : I → Type} [DecidableEq I]

theorem filledBlock_isKey {R : Set (∀ i,A i)} (seed : ∀ i,A i)
    (hseed : IsKeyTuple R seed)
    (hcartesian : {a | Reaches (deletionHull R) seed a}=
      {a | ∀ i,a i∈coordinateImage (deletionHull R) seed i}) :
    IsKey (filledBlockRelation R seed) := by
  classical
  let key : ∀ i,FilledBlockCarrier R seed i :=
    fun i => ⟨seed i,⟨seed,Relation.ReflTransGen.refl,rfl⟩⟩
  refine ⟨key,?_,?_⟩
  · exact hseed.1
  · intro a ha
    have hraw : filledBlockEmbed a∉R := ha
    obtain ⟨f,hf,hfa⟩ := hseed.2 (filledBlockEmbed a) hraw
    have hapath : Reaches (deletionHull R) seed (filledBlockEmbed a) := by
      apply (Eq.to_iff (congrArg (fun Q => filledBlockEmbed a∈Q) hcartesian)).mpr
      exact fun i => (a i).property
    have hmem : ∀ i,∀ b : FilledBlockCarrier R seed i,f i b.val∈coordinateImage (deletionHull R) seed i := by
      intro i b
      obtain ⟨row,hrow,hrowi⟩ := b.property
      have hpath := maps_filledHullPath f hf ((reaches_symm (deletionHull R) hapath).trans hrow)
      change Reaches (deletionHull R) (applyVector f (filledBlockEmbed a)) (applyVector f row) at hpath
      rw [hfa] at hpath
      exact ⟨applyVector f row,hpath,congrArg (f i) hrowi⟩
    let g : UnaryVector (fun i => FilledBlockCarrier R seed i) :=
      fun i b => ⟨f i b.val,hmem i b⟩
    refine ⟨g,?_,?_⟩
    · intro row hrow
      exact hf (filledBlockEmbed row) hrow
    · funext i
      exact Subtype.ext (congrFun hfa i)

theorem core_filledBlock_isKey
    {n k : ℕ} {A : Fin n → Type} [∀ i,Finite (A i)]
    {R : Set (∀ i,A i)} {α : ∀ i,A i} (C : VectorRetraction R α)
    (w : ∀ i,(Fin k → A i) → A i) (hw : ∀ i,IsWeakNearUnanimity (w i))
    (hk : 3≤k) (hn : 3≤n) (hR : IsSubuniverse (productOperation w) R)
    (hα : IsKeyTuple R α) (hαessential : IsEssentialTuple R α)
    (hunique : ∀ i,∀ a ∈ R,∀ b ∈ R,(∀ l,l≠i → a l=b l) → a i=b i)
    {seed : ∀ i,Carrier C i} (hseed : IsKeyTuple (relation C) seed) :
    IsKey (filledBlockRelation (relation C) seed) :=
  filledBlock_isKey seed hseed (core_filled_component_eq_product C w hw hk hn hR hα hαessential hunique hseed)

end ImpDichotomy.CSP.Relations.CoordinateBlocks
