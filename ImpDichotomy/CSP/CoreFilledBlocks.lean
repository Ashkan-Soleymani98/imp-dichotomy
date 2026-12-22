import ImpDichotomy.CSP.CoreFilledCoordinateKeys
import ImpDichotomy.CSP.NeutralComponentSquares

/-!
# Actual Cartesian filled-hull blocks of the reduced minimum core

Every coordinate value in the key-containing filled component occurs in
an actual key tuple. A common compatible special term is therefore
pointed-neutral at all these bases on the whole core. The actual filled
component is compatible with this term, so the two-slot construction
proves it square complete. Finite coordinate path assembly then proves
the component is exactly its Cartesian coordinate product (source9.3).
This filled block is not identified with a generally smaller key-hull
component.
-/

namespace ImpDichotomy.CSP.Relations.CoordinateBlocks

open Algebra KeyRetracts

variable {I : Type} {E : I → Type} [DecidableEq I]

theorem reaches_own_component {Q : Set (∀ i,E i)} {seed a : ∀ i,E i}
    (hpath : Reaches Q seed a) : Reaches {b | Reaches Q seed b} seed a := by
  induction hpath with
  | refl => exact .refl
  | @tail u v hpre hstep ih =>
    have hvpath := hpre.tail hstep
    obtain ⟨_,_,i,b,hvb⟩ := hstep
    exact ih.tail ⟨hpre,hvpath,i,b,hvb⟩

theorem component_eq_product_of_component_squareComplete [Fintype I]
    (Q : Set (∀ i,E i)) (seed : ∀ i,E i)
    (hsquare : SquareComplete {a | Reaches Q seed a}) :
    {a | Reaches Q seed a}={a | ∀ i,a i∈coordinateImage Q seed i} := by
  ext a
  constructor
  · intro ha i
    exact ⟨a,ha,rfl⟩
  · intro ha
    have hpath : Reaches {b | Reaches Q seed b} seed a := by
      apply (reaches_iff_coordinate_images hsquare Relation.ReflTransGen.refl).mpr
      intro i
      obtain ⟨b,hb,hbi⟩ := ha i
      exact ⟨b,reaches_own_component hb,hbi⟩
    exact reaches_mem Relation.ReflTransGen.refl hpath

variable {n k : ℕ} {A : Fin n → Type} [∀ i,Finite (A i)]
  {R : Set (∀ i,A i)} {α : ∀ i,A i} (C : VectorRetraction R α)
  (w : ∀ i,(Fin k → A i) → A i) (hw : ∀ i,IsWeakNearUnanimity (w i))
  (hk : 3≤k) (hn : 3≤n) (hR : IsSubuniverse (productOperation w) R)
  (hα : IsKeyTuple R α) (hαessential : IsEssentialTuple R α)
  (hunique : ∀ i,∀ a ∈ R,∀ b ∈ R,(∀ l,l≠i → a l=b l) → a i=b i)
  {seed : ∀ i,Carrier C i} (hseed : IsKeyTuple (relation C) seed)

include w hw hk hn hR hα hαessential hunique hseed

theorem core_filled_component_squareComplete :
    SquareComplete {a | Reaches (deletionHull (relation C)) seed a} := by
  classical
  have hno : NoDummy (relation C) :=
    (isEssential_iff_exists_essentialTuple.mpr ⟨project C α,essentialTuple_project C hαessential⟩).noDummy
  have hseedHull : seed∈deletionHull (relation C) :=
    Set.mem_iInter.mpr (fun j => (mem_deletionCylinder_iff seed j).mpr ((hseed.isEssentialTuple hno).2 j))
  let cw := operation C w
  have hcw := operation_wnu C w hw
  have hcoreClosed := relation_closed C w hR
  obtain ⟨r,hr,term,hterm⟩ := exists_common_special_term cw hk hcw (project C α)
  let v := fun j => term.operation (cw j)
  have hv : ∀ j,IsSpecialWeakNearUnanimity (v j) := hterm
  have hclosed : IsSubuniverse (productOperation v) (relation C) :=
    product_table_closed_under_term cw hcoreClosed term
  have hcomponent := component_closed v (deletionHull_closed v hclosed) (fun j => (hv j).1.1) seed hseedHull
  apply squareComplete_of_pointed_neutral v (by omega) (fun j => (hv j).1.1) _ hcomponent
  intro i row hrow p x
  exact core_filled_coordinate_special_pointed_eq C w hw hk hn hR hα hαessential hunique hseed
    v hv hclosed i ⟨row i,⟨row,hrow,rfl⟩⟩ p x

theorem core_filled_component_eq_product :
    {a | Reaches (deletionHull (relation C)) seed a}=
      {a | ∀ i,a i∈coordinateImage (deletionHull (relation C)) seed i} :=
  component_eq_product_of_component_squareComplete (deletionHull (relation C)) seed
    (core_filled_component_squareComplete C w hw hk hn hR hα hαessential hunique hseed)

end ImpDichotomy.CSP.Relations.CoordinateBlocks
