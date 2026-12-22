import ImpDichotomy.CSP.CoreFilledBlocks

/-!
# Actual core blocks with only specified coordinate repairs

The partial hull records a repair in each coordinate of `J`, without
asserting repairs in other coordinates. Along a literal partial-hull
path, repair the same chosen coordinate before and after each step.
The two actual rows differ in at most two coordinates, so the proved
core row lemma propagates an actual key component. If `J` has at least
two coordinates, every component coordinate value occurs in a key tuple.
Whole-core special neutrality then proves Cartesianity of this actual
partial component. This is used for the three-repair configuration in
arXiv:1501.04597v2, Lemma 9.9, while retaining its weaker hull semantics.
-/

namespace ImpDichotomy.CSP.Relations.CoordinateBlocks

open Algebra KeyRetracts

variable {I : Type} {E : I → Type} [DecidableEq I]

def partialHull (R : Set (∀ i,E i)) (J : Finset I) : Set (∀ i,E i) :=
  {a | ∀ i∈J,a∈deletionCylinder R i}

omit [DecidableEq I] in
theorem subset_partialHull (R : Set (∀ i,E i)) (J : Finset I) : R⊆partialHull R J := by
  intro a ha i _
  exact ⟨a,ha,fun _ _ => rfl⟩

omit [DecidableEq I] in
theorem deletionHull_subset_partialHull (R : Set (∀ i,E i)) (J : Finset I) :
    deletionHull R⊆partialHull R J :=
  fun _ ha i _ => Set.mem_iInter.mp ha i

omit [DecidableEq I] in
theorem partialHull_closed {r : ℕ} (w : ∀ i,(Fin r → E i) → E i)
    {R : Set (∀ i,E i)} (hR : IsSubuniverse (productOperation w) R) (J : Finset I) :
    IsSubuniverse (productOperation w) (partialHull R J) := by
  intro rows hrows i hi
  exact deletionCylinder_closed w hR i rows (fun p => hrows p i hi)

theorem exists_mem_ne_of_two_le_card (J : Finset I) (hJ : 2≤J.card) (i : I) :
    ∃ q∈J,q≠i := by
  by_contra h
  push_neg at h
  have hsub : J⊆{i} := fun q hq => Finset.mem_singleton.mpr (h q hq)
  have hcard := Finset.card_le_card hsub
  simp only [Finset.card_singleton] at hcard
  omega

variable {n k : ℕ} {A : Fin n → Type} [∀ i,Finite (A i)]
  {R : Set (∀ i,A i)} {α : ∀ i,A i} (C : VectorRetraction R α)
  (w : ∀ i,(Fin k → A i) → A i) (hw : ∀ i,IsWeakNearUnanimity (w i))
  (hk : 3≤k) (hn : 3≤n) (hR : IsSubuniverse (productOperation w) R)
  (hα : IsKeyTuple R α) (hαessential : IsEssentialTuple R α)
  (hunique : ∀ i,∀ a ∈ R,∀ b ∈ R,(∀ l,l≠i → a l=b l) → a i=b i)
  {seed : ∀ i,Carrier C i} (hseed : IsKeyTuple (relation C) seed)

include w hw hk hn hR hα hαessential hunique hseed

theorem core_partial_path_repair_in_key_component (J : Finset (Fin n))
    (a : ∀ i,Carrier C i) (hpath : Reaches (partialHull (relation C) J) seed a)
    (q : Fin n) (hq : q∈J) (b : Carrier C q) (hrow : Function.update a q b∈relation C) :
    ∃ key : ∀ i,Carrier C i,IsKeyTuple (relation C) key ∧
      Reaches (keyHull (relation C)) key (Function.update a q b) := by
  have hprop : ∀ a : ∀ i,Carrier C i,Reaches (partialHull (relation C) J) seed a →
      ∀ b : Carrier C q,Function.update a q b∈relation C →
        ∃ key : ∀ i,Carrier C i,IsKeyTuple (relation C) key ∧
          Reaches (keyHull (relation C)) key (Function.update a q b) := by
    intro a path
    induction path with
    | refl =>
      intro b hb
      exact ⟨seed,hseed,Relation.ReflTransGen.single ⟨Or.inr hseed,Or.inl hb,q,b,rfl⟩⟩
    | @tail u v _ hstep ih =>
      obtain ⟨hu,_,j,c,rfl⟩ := hstep
      intro b hb
      obtain ⟨d,hd⟩ := (mem_deletionCylinder_iff u q).mp (hu q hq)
      obtain ⟨key,hkey,hkeyPath⟩ := ih d hd
      have heq : Function.update (Function.update (Function.update u q d) j c) q b=
          Function.update (Function.update u j c) q b := by
        by_cases hqj : q=j
        · subst j
          simp only [Function.update_idem]
        · rw [Function.update_comm hqj,Function.update_idem]
      have hrows : Function.update (Function.update (Function.update u q d) j c) q b∈relation C := heq.symm ▸ hb
      simpa only [heq] using core_two_coordinate_row_in_key_component C w hw hk hn hR hα hαessential hunique hkey
        (Function.update u q d) hkeyPath j q c b hrows
  exact hprop a hpath b hrow

theorem core_partial_coordinate_keyTuple (J : Finset (Fin n)) (hJ : 2≤J.card)
    (i : Fin n) (base : ↥(coordinateImage (partialHull (relation C) J) seed i)) :
    ∃ key : ∀ i,Carrier C i,IsKeyTuple (relation C) key ∧ key i=base.val := by
  have hno : NoDummy (relation C) :=
    (isEssential_iff_exists_essentialTuple.mpr ⟨project C α,essentialTuple_project C hαessential⟩).noDummy
  have hseedPartial : seed∈partialHull (relation C) J :=
    fun q _ => (mem_deletionCylinder_iff seed q).mpr ((hseed.isEssentialTuple hno).2 q)
  obtain ⟨a,hpath,hai⟩ := base.property
  have haPartial := reaches_mem hseedPartial hpath
  obtain ⟨q,hq,hqi⟩ := exists_mem_ne_of_two_le_card J hJ i
  obtain ⟨b,hb⟩ := (mem_deletionCylinder_iff a q).mp (haPartial q hq)
  obtain ⟨key,hkey,hkeyPath⟩ := core_partial_path_repair_in_key_component C w hw hk hn hR hα
    hαessential hunique hseed J a hpath q hq b hb
  have hbase : base.val∈coordinateImage (keyHull (relation C)) key i := by
    refine ⟨Function.update a q b,hkeyPath,?_⟩
    simpa only [Function.update_of_ne (Ne.symm hqi)] using hai
  exact exists_keyTuple_with_block_coordinate C hα hαessential hunique hkey i q (Ne.symm hqi) ⟨base.val,hbase⟩

theorem core_partial_coordinate_special_pointed_eq (J : Finset (Fin n)) (hJ : 2≤J.card)
    {r : ℕ} (v : ∀ i,(Fin r → Carrier C i) → Carrier C i)
    (hv : ∀ i,IsSpecialWeakNearUnanimity (v i))
    (hclosed : IsSubuniverse (productOperation v) (relation C))
    (i : Fin n) (base : ↥(coordinateImage (partialHull (relation C) J) seed i))
    (p : Fin r) (x : Carrier C i) : pointed (v i) p base.val x=x := by
  obtain ⟨key,hkey,hkeyi⟩ := core_partial_coordinate_keyTuple C w hw hk hn hR hα hαessential
    hunique hseed J hJ i base
  have h := special_pointed_eq_at_block_coordinate C v hv hclosed hunique hα hαessential hkey
    (by simpa only [Fintype.card_fin] using hn) i ⟨key i,⟨key,Relation.ReflTransGen.refl,rfl⟩⟩ p x
  simpa only [hkeyi] using h

theorem core_partial_component_squareComplete (J : Finset (Fin n)) (hJ : 2≤J.card) :
    SquareComplete {a | Reaches (partialHull (relation C) J) seed a} := by
  classical
  have hno : NoDummy (relation C) :=
    (isEssential_iff_exists_essentialTuple.mpr ⟨project C α,essentialTuple_project C hαessential⟩).noDummy
  have hseedPartial : seed∈partialHull (relation C) J :=
    fun q _ => (mem_deletionCylinder_iff seed q).mpr ((hseed.isEssentialTuple hno).2 q)
  let cw := operation C w
  have hcw := operation_wnu C w hw
  have hcoreClosed := relation_closed C w hR
  obtain ⟨r,hr,term,hterm⟩ := exists_common_special_term cw hk hcw (project C α)
  let v := fun j => term.operation (cw j)
  have hv : ∀ j,IsSpecialWeakNearUnanimity (v j) := hterm
  have hclosed : IsSubuniverse (productOperation v) (relation C) :=
    product_table_closed_under_term cw hcoreClosed term
  have hcomponent := component_closed v (partialHull_closed v hclosed J)
    (fun j => (hv j).1.1) seed hseedPartial
  apply squareComplete_of_pointed_neutral v (by omega) (fun j => (hv j).1.1) _ hcomponent
  intro i row hrow p x
  exact core_partial_coordinate_special_pointed_eq C w hw hk hn hR hα hαessential hunique hseed
    J hJ v hv hclosed i ⟨row i,⟨row,hrow,rfl⟩⟩ p x

theorem core_partial_component_eq_product (J : Finset (Fin n)) (hJ : 2≤J.card) :
    {a | Reaches (partialHull (relation C) J) seed a}=
      {a | ∀ i,a i∈coordinateImage (partialHull (relation C) J) seed i} :=
  component_eq_product_of_component_squareComplete (partialHull (relation C) J) seed
    (core_partial_component_squareComplete C w hw hk hn hR hα hαessential hunique hseed J hJ)

end ImpDichotomy.CSP.Relations.CoordinateBlocks
