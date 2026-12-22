import ImpDichotomy.CSP.CoreBlockAffine

/-!
# Actual key coordinates and special pointed identities on core blocks

Every coordinate value in a key block occurs in an actual key tuple:
if a chosen row is inside the relation, change a different coordinate
inside the proved nontrivial block. Reduced uniqueness excludes that new
row. The interpolation and minimum-core arguments then make every pointed
map at that coordinate value bijective on the whole core carrier. For a
special WNU, its actual idempotence makes that map the identity.
-/

namespace ImpDichotomy.CSP.Relations.KeyRetracts

open Algebra CoordinateBlocks

variable {I : Type} {A : I → Type} [Fintype I] [DecidableEq I]

theorem exists_two_other_coordinates (hI : 3≤Fintype.card I) (i : I) :
    ∃ j l : I,i≠j ∧ i≠l ∧ j≠l := by
  obtain ⟨j,_,hji⟩ := Finset.exists_mem_ne (s := Finset.univ)
    (by simpa using (show 1<Fintype.card I by omega)) i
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
  exact ⟨j,l,hji.symm,hli.symm,hlj.symm⟩

variable [∀ i,Finite (A i)] {R : Set (∀ i,A i)} {α : ∀ i,A i}
  (C : VectorRetraction R α)

theorem exists_keyTuple_with_block_coordinate
    (hα : IsKeyTuple R α) (hαessential : IsEssentialTuple R α)
    (hunique : ∀ i,∀ a ∈ R,∀ b ∈ R,(∀ l,l≠i → a l=b l) → a i=b i)
    {seed : ∀ i,Carrier C i} (hseed : IsKeyTuple (relation C) seed)
    (i j : I) (hij : i≠j) (v : BlockCarrier (relation C) seed i) :
    ∃ a : ∀ i,Carrier C i,IsKeyTuple (relation C) a ∧ a i=v.val := by
  have hno : NoDummy (relation C) :=
    (isEssential_iff_exists_essentialTuple.mpr ⟨project C α,essentialTuple_project C hαessential⟩).noDummy
  have hsq : SquareComplete (keyHull (relation C)) := core_keyHull_square C hα hunique
  obtain ⟨c,hc,hci⟩ := v.property
  let a := Function.update seed i v.val
  have hapath : Reaches (keyHull (relation C)) seed a := by
    have h := reaches_coordinate_update hsq (Or.inr hseed) hc i
    rw [hci] at h
    exact h
  have haQ := reaches_mem (Or.inr hseed) hapath
  by_cases haR : a ∈ relation C
  · letI : Nontrivial (BlockCarrier (relation C) seed j) :=
      blockCarrier_nontrivial_of_key seed hseed hno j
    have haj : a j ∈ coordinateImage (keyHull (relation C)) seed j := ⟨a,hapath,rfl⟩
    obtain ⟨b,hbne⟩ := exists_ne (⟨a j,haj⟩ : BlockCarrier (relation C) seed j)
    obtain ⟨d,hd,hdj⟩ := b.property
    have hnext : Reaches (keyHull (relation C)) a (Function.update a j b.val) := by
      have hpath := (reaches_symm (keyHull (relation C)) hapath).trans hd
      have h := reaches_coordinate_update hsq haQ hpath j
      rw [hdj] at h
      exact h
    have hnewQ := reaches_mem haQ hnext
    have hnewNotR : Function.update a j b.val ∉ relation C := by
      intro hnew
      have h := relation_unique_completion C hunique j haR hnew
        (fun l hlj => (Function.update_of_ne hlj _ _).symm)
      apply hbne
      exact Subtype.ext (by simpa only [Function.update_self] using h.symm)
    refine ⟨Function.update a j b.val,hnewQ.resolve_left hnewNotR,?_⟩
    simp only [a,Function.update_of_ne hij,Function.update_self]
  · exact ⟨a,haQ.resolve_left haR,Function.update_self _ _ _⟩

theorem compatible_core_pointed_bijective {k : ℕ}
    (v : ∀ i,(Fin k → Carrier C i) → Carrier C i)
    (hv : ∀ i,IsWeakNearUnanimity (v i))
    (hclosed : IsSubuniverse (productOperation v) (relation C))
    (hunique : ∀ i,∀ a ∈ R,∀ b ∈ R,(∀ l,l≠i → a l=b l) → a i=b i)
    (hα : IsKeyTuple R α) {β : ∀ i,Carrier C i} (hβ : IsKeyTuple (relation C) β)
    (hβessential : IsEssentialTuple (relation C) β) (hI : 3≤Fintype.card I)
    (i : I) (p : Fin k) : Function.Bijective (pointed (v i) p (β i)) := by
  obtain ⟨j,l,hij,hil,hjl⟩ := exists_two_other_coordinates hI i
  obtain ⟨u,u',hu,hu',hui,hu'i,q,hout⟩ := exists_insertion_outside hclosed
    (fun z => (hv z).1)
    (fun z a ha b hb hab => relation_unique_completion C hunique z ha hb hab) hβessential j l hjl
  have hbij := arbitrary_key_preserver_bijective C hα hβ
    (insertionVector_preserves hclosed hu hu' q) hout
  have hcoordinate := coordinate_bijective_of_vector_bijective β hbij i
  rw [insertionVector_eq_pointed i (hui i hij) (hu'i i hil) q] at hcoordinate
  have heq : pointed (v i) q (β i)=pointed (v i) p (β i) :=
    funext (fun x => (hv i).2 (β i) x q p)
  exact heq ▸ hcoordinate

theorem special_pointed_eq_at_block_coordinate {k : ℕ}
    (v : ∀ i,(Fin k → Carrier C i) → Carrier C i)
    (hv : ∀ i,IsSpecialWeakNearUnanimity (v i))
    (hclosed : IsSubuniverse (productOperation v) (relation C))
    (hunique : ∀ i,∀ a ∈ R,∀ b ∈ R,(∀ l,l≠i → a l=b l) → a i=b i)
    (hα : IsKeyTuple R α) (hαessential : IsEssentialTuple R α)
    {seed : ∀ i,Carrier C i} (hseed : IsKeyTuple (relation C) seed)
    (hI : 3≤Fintype.card I) (i : I) (base : BlockCarrier (relation C) seed i)
    (p : Fin k) (x : Carrier C i) : pointed (v i) p base.val x=x := by
  obtain ⟨j,_,hij,_,_⟩ := exists_two_other_coordinates hI i
  obtain ⟨β,hβ,hβi⟩ := exists_keyTuple_with_block_coordinate C hα hαessential hunique hseed i j hij base
  have hno : NoDummy (relation C) :=
    (isEssential_iff_exists_essentialTuple.mpr ⟨project C α,essentialTuple_project C hαessential⟩).noDummy
  have hbij := compatible_core_pointed_bijective C v (fun z => (hv z).1) hclosed hunique hα hβ
    (hβ.isEssentialTuple hno) hI i p
  rw [hβi] at hbij
  obtain ⟨y,rfl⟩ := hbij.2 x
  exact (hv i).2 p base.val y

end ImpDichotomy.CSP.Relations.KeyRetracts
