import ImpDichotomy.CSP.ThreeCoordinateSections
import ImpDichotomy.CSP.CoreThreeRepairAffine
import ImpDichotomy.CSP.CoreFilledBlockAffine

/-!
# Exact filled-hull semantics of the fixed-outside three-coordinate section

A repair of the literal ternary section is exactly a repair at the
corresponding selected original coordinate. Actual hull paths lift to
the selected-coordinate partial hull. Conversely, Cartesianity of that
partial component assembles section paths from its coordinate values.
Thus the two actual block coordinate carriers are explicitly equivalent.
-/

namespace ImpDichotomy.CSP.Relations.CoordinateBlocks

variable {I : Type} [DecidableEq I] {E : I → Type}

def rawThreeSection (R : Set (∀ q,E q)) (base : ∀ q,E q) (e : Fin 3 → I) :
    Set (∀ r,E (e r)) := {a | threeSectionEmbed e base a∈R}

def threeSectionBase (base : ∀ q,E q) (e : Fin 3 → I) : ∀ r,E (e r) := fun r => base (e r)

theorem threeSectionEmbed_base (e : Fin 3 → I) (base : ∀ q,E q) :
    threeSectionEmbed e base (threeSectionBase base e)=base := by
  simp only [threeSectionEmbed,threeSectionBase,Function.update_eq_self]

theorem rawThreeSection_hull_iff (R : Set (∀ q,E q)) (base : ∀ q,E q)
    (e : Fin 3 → I) (he : Function.Injective e) (a : ∀ r,E (e r)) :
    a∈deletionHull (rawThreeSection R base e) ↔
      threeSectionEmbed e base a∈partialHull R (threeRepairCoordinates e) := by
  constructor
  · intro ha q hq
    obtain ⟨r,_,rfl⟩ := Finset.mem_image.mp hq
    obtain ⟨b,hb⟩ := (mem_deletionCylinder_iff a r).mp (Set.mem_iInter.mp ha r)
    apply (mem_deletionCylinder_iff _ (e r)).mpr
    refine ⟨b,?_⟩
    change threeSectionEmbed e base (Function.update a r b)∈R at hb
    rwa [threeSectionEmbed_update e he] at hb
  · intro ha
    apply Set.mem_iInter.mpr
    intro r
    obtain ⟨b,hb⟩ := (mem_deletionCylinder_iff _ (e r)).mp (ha (e r) (mem_threeRepairCoordinates e r))
    apply (mem_deletionCylinder_iff a r).mpr
    refine ⟨b,?_⟩
    change threeSectionEmbed e base (Function.update a r b)∈R
    rwa [threeSectionEmbed_update e he]

theorem rawThreeSection_hull_path_lift (R : Set (∀ q,E q)) (base : ∀ q,E q)
    (e : Fin 3 → I) (he : Function.Injective e) {a b : ∀ r,E (e r)}
    (hpath : Reaches (deletionHull (rawThreeSection R base e)) a b) :
    Reaches (partialHull R (threeRepairCoordinates e))
      (threeSectionEmbed e base a) (threeSectionEmbed e base b) := by
  induction hpath with
  | refl => exact .refl
  | @tail u v _ hstep ih =>
    obtain ⟨hu,hv,r,c,rfl⟩ := hstep
    have hnext := ih.tail ⟨(rawThreeSection_hull_iff R base e he u).mp hu,
      (rawThreeSection_hull_iff R base e he _).mp hv,e r,c,threeSectionEmbed_update e he base u r c⟩
    exact hnext

theorem rawThreeSection_coordinate_to_partial
    (R : Set (∀ q,E q)) (base : ∀ q,E q) (e : Fin 3 → I) (he : Function.Injective e)
    (r : Fin 3) (x : FilledBlockCarrier (rawThreeSection R base e) (threeSectionBase base e) r) :
    x.val∈coordinateImage (partialHull R (threeRepairCoordinates e)) base (e r) := by
  obtain ⟨a,hpath,har⟩ := x.property
  have hlift := rawThreeSection_hull_path_lift R base e he hpath
  rw [threeSectionEmbed_base] at hlift
  exact ⟨threeSectionEmbed e base a,hlift,(threeSectionEmbed_selected e he base a r).trans har⟩

theorem rawThreeSection_path_of_partial_coordinates
    (R : Set (∀ q,E q)) (base : ∀ q,E q) (e : Fin 3 → I) (he : Function.Injective e)
    (hbase : base∈partialHull R (threeRepairCoordinates e))
    (hcartesian : {a | Reaches (partialHull R (threeRepairCoordinates e)) base a}=
      {a | ∀ q,a q∈coordinateImage (partialHull R (threeRepairCoordinates e)) base q})
    (a : ∀ r,E (e r))
    (ha : ∀ r,a r∈coordinateImage (partialHull R (threeRepairCoordinates e)) base (e r)) :
    Reaches (deletionHull (rawThreeSection R base e)) (threeSectionBase base e) a := by
  let Q : Set (∀ r,E (e r)) :=
    {a | ∀ r,a r∈coordinateImage (partialHull R (threeRepairCoordinates e)) base (e r)}
  have hQbase : threeSectionBase base e∈Q :=
    fun r => ⟨base,Relation.ReflTransGen.refl,rfl⟩
  have hQhull : Q⊆deletionHull (rawThreeSection R base e) := by
    intro b hb
    apply (rawThreeSection_hull_iff R base e he b).mpr
    have hpath := threeSectionEmbed_in_partial_component base (threeRepairCoordinates e) hcartesian e he
      (fun r => ⟨b r,hb r⟩)
    exact reaches_mem hbase hpath
  have hQsquare : SquareComplete Q := by
    intro b i j hij c d hfirst hsecond _ r
    by_cases hri : r=i
    · subst r
      simpa only [Function.update_of_ne hij] using hsecond i
    · simpa only [Function.update_of_ne hri] using hfirst r
  have hpath : Reaches Q (threeSectionBase base e) a := by
    apply (reaches_iff_coordinate_images hQsquare hQbase).mpr
    intro r
    have hnew : Function.update (threeSectionBase base e) r (a r)∈Q := by
      intro t
      by_cases htr : t=r
      · subst t; simpa only [Function.update_self] using ha r
      · simpa only [Function.update_of_ne htr] using hQbase t
    exact ⟨Function.update (threeSectionBase base e) r (a r),
      Relation.ReflTransGen.single ⟨hQbase,hnew,r,a r,rfl⟩,Function.update_self _ _ _⟩
  exact hpath.mono (by rintro u v ⟨hu,hv,r,c,hvupdate⟩; exact ⟨hQhull hu,hQhull hv,r,c,hvupdate⟩)

def rawThreeSectionCarrierEquiv
    (R : Set (∀ q,E q)) (base : ∀ q,E q) (e : Fin 3 → I) (he : Function.Injective e)
    (hbase : base∈partialHull R (threeRepairCoordinates e))
    (hcartesian : {a | Reaches (partialHull R (threeRepairCoordinates e)) base a}=
      {a | ∀ q,a q∈coordinateImage (partialHull R (threeRepairCoordinates e)) base q}) (r : Fin 3) :
    FilledBlockCarrier (rawThreeSection R base e) (threeSectionBase base e) r ≃
      PartialBlockCarrier R base (threeRepairCoordinates e) (e r) where
  toFun x := ⟨x.val,rawThreeSection_coordinate_to_partial R base e he r x⟩
  invFun x := ⟨x.val,by
    let a := Function.update (threeSectionBase base e) r x.val
    have ha : ∀ t,a t∈coordinateImage (partialHull R (threeRepairCoordinates e)) base (e t) := by
      intro t
      by_cases htr : t=r
      · subst t; simpa only [a,Function.update_self] using x.property
      · rw [show a t=base (e t) from Function.update_of_ne htr _ _]
        exact ⟨base,Relation.ReflTransGen.refl,rfl⟩
    exact ⟨a,rawThreeSection_path_of_partial_coordinates R base e he hbase hcartesian a ha,
      Function.update_self _ _ _⟩⟩
  left_inv _ := Subtype.ext rfl
  right_inv _ := Subtype.ext rfl

end ImpDichotomy.CSP.Relations.CoordinateBlocks
