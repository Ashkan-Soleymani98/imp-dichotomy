import ImpDichotomy.CSP.ReducedKeyPointedMaps

/-!
# Bijective WNU pointed maps at actual core key tuples

This closes the reduced-table form of Zhuk Lemma 7.10: in every coordinate
distinct from two actual repair coordinates, the WNU pointed map at a
core key tuple is a permutation. The finite core and the offending
interpolation vector are constructed by the preceding proved lemmas.
-/

namespace ImpDichotomy.CSP.Relations.KeyRetracts

open Algebra

variable {I : Type} {A : I → Type} {R : Set (∀ i,A i)} {α : ∀ i,A i}
  [Finite I] [∀ i,Finite (A i)] (C : VectorRetraction R α)

theorem arbitrary_key_preserver_bijective (hα : IsKeyTuple R α)
    {β : ∀ i,Carrier C i} (hβ : IsKeyTuple (relation C) β)
    {g : UnaryVector (fun i => ↥(Carrier C i))} (hg : PreservesVector (relation C) g)
    (hout : applyVector g β ∉ relation C) : Function.Bijective (applyVector g) := by
  obtain ⟨f,hf,hfβ⟩ := hβ.2 (project C α) (keyTuple_project C hα).1
  have hfbij := key_preserver_bijective C hα hf (hfβ ▸ hβ.1)
  let gf : UnaryVector (fun i => ↥(Carrier C i)) := fun i a => g i (f i a)
  have hgf : PreservesVector (relation C) gf := fun a ha => hg _ (hf a ha)
  have hgfout : applyVector gf (project C α) ∉ relation C := by
    change applyVector g (applyVector f (project C α)) ∉ relation C
    rw [hfβ]
    exact hout
  have hgfbij := key_preserver_bijective C hα hgf hgfout
  constructor
  · intro a b hab
    obtain ⟨a',rfl⟩ := hfbij.2 a
    obtain ⟨b',rfl⟩ := hfbij.2 b
    exact congrArg (applyVector f) (hgfbij.1 hab)
  · intro a
    obtain ⟨b,hb⟩ := hgfbij.2 a
    exact ⟨applyVector f b,hb⟩

theorem pointed_bijective_at_key [DecidableEq I] {k : ℕ}
    (w : ∀ i,(Fin k → A i) → A i) (hw : ∀ i,IsWeakNearUnanimity (w i))
    (hR : IsSubuniverse (productOperation w) R)
    (hunique : ∀ i,∀ a ∈ R,∀ b ∈ R,(∀ l,l≠i → a l=b l) → a i=b i)
    (hα : IsKeyTuple R α) {β : ∀ i,Carrier C i} (hβ : IsKeyTuple (relation C) β)
    (hβessential : IsEssentialTuple (relation C) β)
    (i j l : I) (hij : i≠j) (hil : i≠l) (hjl : j≠l) (p : Fin k) :
    Function.Bijective (fun x => pointed (operation C w i) p (β i) x) := by
  have hcw := operation_wnu C w hw
  have hclosed := relation_closed C w hR
  have huniq := relation_unique_completion C hunique
  obtain ⟨u,v,hu,hv,hui,hvi,q,hout⟩ := exists_insertion_outside hclosed
    (fun z => (hcw z).1) (fun z a ha b hb hab => huniq z ha hb hab) hβessential j l hjl
  have hbij := arbitrary_key_preserver_bijective C hα hβ
    (insertionVector_preserves hclosed hu hv q) hout
  have hcoordinate := coordinate_bijective_of_vector_bijective β hbij i
  rw [insertionVector_eq_pointed i (hui i hij) (hvi i hil) q] at hcoordinate
  have heq : (fun x => pointed (operation C w i) q (β i) x)=
      fun x => pointed (operation C w i) p (β i) x := by
    funext x
    exact (hcw i).2 (β i) x q p
  exact heq ▸ hcoordinate

theorem pointed_bijective_at_key_of_three_le [Fintype I] [DecidableEq I] {k : ℕ}
    (w : ∀ i,(Fin k → A i) → A i) (hw : ∀ i,IsWeakNearUnanimity (w i))
    (hR : IsSubuniverse (productOperation w) R)
    (hunique : ∀ i,∀ a ∈ R,∀ b ∈ R,(∀ l,l≠i → a l=b l) → a i=b i)
    (hα : IsKeyTuple R α) {β : ∀ i,Carrier C i} (hβ : IsKeyTuple (relation C) β)
    (hβessential : IsEssentialTuple (relation C) β) (hI : 3≤Fintype.card I)
    (i : I) (p : Fin k) : Function.Bijective (fun x => pointed (operation C w i) p (β i) x) := by
  classical
  obtain ⟨j,_,hji⟩ := Finset.exists_mem_ne (s := Finset.univ) (by simpa using (show 1<Fintype.card I by omega)) i
  have hex : ∃ l : I,l≠i ∧ l≠j := by
    by_contra h
    push_neg at h
    have hsub : (Finset.univ : Finset I) ⊆ {i,j} := by
      intro l _
      by_cases hi : l=i
      · exact Finset.mem_insert.mpr (Or.inl hi)
      · exact Finset.mem_insert.mpr (Or.inr (Finset.mem_singleton.mpr (h l hi)))
    have hcard := Finset.card_le_card hsub
    have htwo : ({i,j} : Finset I).card≤2 := Finset.card_le_two
    simp only [Finset.card_univ] at hcard
    omega
  obtain ⟨l,hli,hlj⟩ := hex
  exact pointed_bijective_at_key C w hw hR hunique hα hβ hβessential
    i j l hji.symm hli.symm hlj.symm p

end ImpDichotomy.CSP.Relations.KeyRetracts
