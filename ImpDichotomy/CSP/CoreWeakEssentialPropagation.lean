import ImpDichotomy.CSP.CoreBlockGlobalContexts

/-!
# Actual reduced-core rows near a key block have a key neighbor

Global context synchronization and literal coordinate uniqueness give a
shorter proof of the reduced form of source9.1: any actual row sharing
one coordinate value with a key block has an actual neighboring key
tuple. In arity at least3 this applies to any actual row two coordinate
changes from a row of the key block. No weak-essential tuple is needed
for this stronger unique-completion specialization.
-/

namespace ImpDichotomy.CSP.Relations.CoordinateBlocks

open Algebra KeyRetracts

variable {n k : ℕ} {A : Fin n → Type} [∀ i,Finite (A i)]
  {R : Set (∀ i,A i)} {α : ∀ i,A i} (C : VectorRetraction R α)
  (w : ∀ i,(Fin k → A i) → A i) (hw : ∀ i,IsWeakNearUnanimity (w i))
  (hk : 3≤k) (hn : 3≤n) (hR : IsSubuniverse (productOperation w) R)
  (hα : IsKeyTuple R α) (hαessential : IsEssentialTuple R α)
  (hunique : ∀ i,∀ a ∈ R,∀ b ∈ R,(∀ l,l≠i → a l=b l) → a i=b i)
  {seed : ∀ i,Carrier C i} (hseed : IsKeyTuple (relation C) seed)

include w hw hk hn hR hα hαessential hunique hseed

theorem core_row_key_neighbor_of_shared_coordinate
    (context : ∀ i,Carrier C i) (hc : context∈relation C)
    (i : Fin n) (ha : context i∈coordinateImage (keyHull (relation C)) seed i) :
    ∃ b : Carrier C i,b≠context i ∧ IsKeyTuple (relation C) (Function.update context i b) := by
  have hno : NoDummy (relation C) :=
    (isEssential_iff_exists_essentialTuple.mpr ⟨project C α,essentialTuple_project C hαessential⟩).noDummy
  letI := blockCarrier_nontrivial_of_key seed hseed hno i
  obtain ⟨b,hb⟩ := exists_ne (⟨context i,ha⟩ : BlockCarrier (relation C) seed i)
  have hmem := (core_keyHull_context_iff C w hw hk hn hR hα hαessential hunique hseed i context ha b).mp
    (Or.inl hc)
  have hnot : Function.update context i b.val∉relation C := by
    intro hupdate
    have heq := relation_unique_completion C hunique i hc hupdate
      (fun j hji => (Function.update_of_ne hji _ _).symm)
    apply hb
    exact Subtype.ext (by simpa only [Function.update_self] using heq.symm)
  refine ⟨b.val,?_,hmem.resolve_left hnot⟩
  intro heq
  exact hb (Subtype.ext heq)

theorem core_row_in_key_component_of_shared_coordinate
    (context : ∀ i,Carrier C i) (hc : context∈relation C)
    (i : Fin n) (ha : context i∈coordinateImage (keyHull (relation C)) seed i) :
    ∃ key : ∀ i,Carrier C i,IsKeyTuple (relation C) key ∧ Reaches (keyHull (relation C)) key context := by
  obtain ⟨b,_,hkey⟩ := core_row_key_neighbor_of_shared_coordinate C w hw hk hn hR hα hαessential
    hunique hseed context hc i ha
  refine ⟨Function.update context i b,hkey,?_⟩
  apply reaches_symm
  exact Relation.ReflTransGen.single ⟨Or.inl hc,Or.inr hkey,i,b,rfl⟩

theorem core_two_coordinate_row_in_key_component
    (a : ∀ i,Carrier C i) (hpath : Reaches (keyHull (relation C)) seed a)
    (i j : Fin n) (b : Carrier C i) (c : Carrier C j)
    (hc : Function.update (Function.update a i b) j c∈relation C) :
    ∃ key : ∀ i,Carrier C i,IsKeyTuple (relation C) key ∧
      Reaches (keyHull (relation C)) key (Function.update (Function.update a i b) j c) := by
  obtain ⟨j',l',hij',hil',hj'l'⟩ := exists_two_other_coordinates
    (by simpa only [Fintype.card_fin] using hn) i
  have hex : ∃ l : Fin n,l≠i ∧ l≠j := by
    by_cases hj : j'=j
    · exact ⟨l',hil'.symm,fun h => hj'l' (hj.trans h.symm)⟩
    · exact ⟨j',hij'.symm,hj⟩
  obtain ⟨l,hli,hlj⟩ := hex
  apply core_row_in_key_component_of_shared_coordinate C w hw hk hn hR hα hαessential hunique hseed _ hc l
  have hla : a l∈coordinateImage (keyHull (relation C)) seed l := ⟨a,hpath,rfl⟩
  simpa only [Function.update_of_ne hlj,Function.update_of_ne hli] using hla

end ImpDichotomy.CSP.Relations.CoordinateBlocks
