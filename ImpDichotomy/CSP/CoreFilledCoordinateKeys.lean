import ImpDichotomy.CSP.CoreWeakEssentialPropagation
import ImpDichotomy.CSP.EssentialHullMaps

/-!
# Every coordinate of the key-containing filled component occurs in a key tuple

At each actual one-coordinate hull step choose an actual relation repair
in that coordinate. Any relation repair at the next endpoint is at most
two coordinate changes from this row. The proved reduced9.1 leaf supplies
its actual key neighbor. Induction propagates this to every repair along
the literal filled-hull path, and repairing a different coordinate keeps
the displayed coordinate value unchanged.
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

theorem core_filled_path_repair_in_key_component
    (a : ∀ i,Carrier C i) (hpath : Reaches (deletionHull (relation C)) seed a)
    (i : Fin n) (b : Carrier C i) (hrow : Function.update a i b∈relation C) :
    ∃ key : ∀ i,Carrier C i,IsKeyTuple (relation C) key ∧
      Reaches (keyHull (relation C)) key (Function.update a i b) := by
  have hprop : ∀ a : ∀ i,Carrier C i,Reaches (deletionHull (relation C)) seed a →
      ∀ i : Fin n,∀ b : Carrier C i,Function.update a i b∈relation C →
        ∃ key : ∀ i,Carrier C i,IsKeyTuple (relation C) key ∧
          Reaches (keyHull (relation C)) key (Function.update a i b) := by
    intro a path
    induction path with
    | refl =>
      intro i b hb
      exact ⟨seed,hseed,Relation.ReflTransGen.single ⟨Or.inr hseed,Or.inl hb,i,b,rfl⟩⟩
    | @tail u v _ hstep ih =>
      obtain ⟨hu,_,j,c,rfl⟩ := hstep
      intro i b hb
      obtain ⟨d,hd⟩ := (mem_deletionCylinder_iff u j).mp (Set.mem_iInter.mp hu j)
      obtain ⟨key,hkey,hkeyPath⟩ := ih j d hd
      have hrows : Function.update (Function.update (Function.update u j d) j c) i b∈relation C := by
        simpa only [Function.update_idem] using hb
      have h := core_two_coordinate_row_in_key_component C w hw hk hn hR hα hαessential hunique hkey
        (Function.update u j d) hkeyPath j i c b hrows
      simpa only [Function.update_idem] using h
  exact hprop a hpath i b hrow

theorem core_filled_coordinate_keyTuple
    (i : Fin n) (base : ↥(coordinateImage (deletionHull (relation C)) seed i)) :
    ∃ key : ∀ i,Carrier C i,IsKeyTuple (relation C) key ∧ key i=base.val := by
  have hno : NoDummy (relation C) :=
    (isEssential_iff_exists_essentialTuple.mpr ⟨project C α,essentialTuple_project C hαessential⟩).noDummy
  have hseedHull : seed∈deletionHull (relation C) :=
    Set.mem_iInter.mpr (fun j => (mem_deletionCylinder_iff seed j).mpr ((hseed.isEssentialTuple hno).2 j))
  obtain ⟨a,hpath,hai⟩ := base.property
  have haHull := reaches_mem hseedHull hpath
  obtain ⟨j,_,hij,_,_⟩ := exists_two_other_coordinates (by simpa only [Fintype.card_fin] using hn) i
  obtain ⟨b,hb⟩ := (mem_deletionCylinder_iff a j).mp (Set.mem_iInter.mp haHull j)
  obtain ⟨key,hkey,hkeyPath⟩ := core_filled_path_repair_in_key_component C w hw hk hn hR hα hαessential
    hunique hseed a hpath j b hb
  have hbase : base.val∈coordinateImage (keyHull (relation C)) key i := by
    refine ⟨Function.update a j b,hkeyPath,?_⟩
    simpa only [Function.update_of_ne hij] using hai
  exact exists_keyTuple_with_block_coordinate C hα hαessential hunique hkey i j hij ⟨base.val,hbase⟩

theorem core_filled_coordinate_special_pointed_eq {r : ℕ}
    (v : ∀ i,(Fin r → Carrier C i) → Carrier C i)
    (hv : ∀ i,IsSpecialWeakNearUnanimity (v i))
    (hclosed : IsSubuniverse (productOperation v) (relation C))
    (i : Fin n) (base : ↥(coordinateImage (deletionHull (relation C)) seed i))
    (p : Fin r) (x : Carrier C i) : pointed (v i) p base.val x=x := by
  obtain ⟨key,hkey,hkeyi⟩ := core_filled_coordinate_keyTuple C w hw hk hn hR hα hαessential hunique hseed i base
  have h := special_pointed_eq_at_block_coordinate C v hv hclosed hunique hα hαessential hkey
    (by simpa only [Fintype.card_fin] using hn) i ⟨key i,⟨key,Relation.ReflTransGen.refl,rfl⟩⟩ p x
  simpa only [hkeyi] using h

end ImpDichotomy.CSP.Relations.CoordinateBlocks
