import ImpDichotomy.CSP.ThreeRepairArityReadback

/-!
# The actual three-repair target path in the missing-corner configuration

Two original filled-hull corners supply the first two target repairs.
The actual essential core seed supplies the third. The seed and the
missing corner differ only in that third coordinate, so three literal
one-coordinate steps lead from the seed to the original first corner.
No full-hull membership of the missing corner is used.
-/

namespace ImpDichotomy.CSP.Relations.CoordinateBlocks

variable {I : Type} [DecidableEq I] {A B : I → Type}

theorem threeCorner_mapped_partial_path
    {R : Set (∀ q,A q)} {S : Set (∀ q,B q)}
    (Ω : ∀ q,A q → B q) (hΩ : ∀ a∈R,mapCoordinates Ω a∈S)
    (a : ∀ q,A q) (i j l : I) (hij : i≠j)
    (b : A i) (c : A j)
    (ha : a∈deletionHull R) (hfirst : Function.update a i b∈deletionHull R)
    (hsecond : Function.update a j c∈deletionHull R)
    (z : A l) (seed : ∀ q,B q)
    (hseedMap : mapCoordinates Ω
      (Function.update (Function.update (Function.update a i b) j c) l z)=seed)
    (hseed : IsEssentialTuple S seed) :
    Reaches (partialHull S (threeRepairCoordinates (![i,j,l] : Fin 3 → I))) seed (mapCoordinates Ω a) ∧
      ∀ q,(∀ r,q≠(![i,j,l] : Fin 3 → I) r) → Ω q (a q)=seed q := by
  let e : Fin 3 → I := ![i,j,l]
  let δ := Function.update (Function.update a i b) j c
  let β := Function.update a i b
  let Q := partialHull S (threeRepairCoordinates e)
  have hseedQ : seed∈Q :=
    fun q _ => (mem_deletionCylinder_iff seed q).mpr (hseed.2 q)
  have hδQ : mapCoordinates Ω δ∈Q := by
    intro q hq
    obtain ⟨r,_,rfl⟩ := Finset.mem_image.mp hq
    fin_cases r
    · change mapCoordinates Ω δ∈deletionCylinder S i
      obtain ⟨d,hd⟩ := (mem_deletionCylinder_iff (Function.update a j c) i).mp
        (Set.mem_iInter.mp hsecond i)
      have hrow : Function.update δ i d∈R := by
        dsimp only [δ]
        rwa [Function.update_comm hij,Function.update_idem]
      apply (mem_deletionCylinder_iff _ i).mpr
      exact ⟨Ω i d,by rw [← mapCoordinates_update]; exact hΩ _ hrow⟩
    · change mapCoordinates Ω δ∈deletionCylinder S j
      obtain ⟨d,hd⟩ := (mem_deletionCylinder_iff β j).mp (Set.mem_iInter.mp hfirst j)
      have hrow : Function.update δ j d∈R := by
        simpa only [δ,Function.update_idem] using hd
      apply (mem_deletionCylinder_iff _ j).mpr
      exact ⟨Ω j d,by rw [← mapCoordinates_update]; exact hΩ _ hrow⟩
    · change mapCoordinates Ω δ∈deletionCylinder S l
      obtain ⟨d,hd⟩ := hseed.2 l
      have hseedEq : seed=Function.update (mapCoordinates Ω δ) l (Ω l z) := by
        rw [← hseedMap,mapCoordinates_update]
      apply (mem_deletionCylinder_iff _ l).mpr
      exact ⟨d,by simpa only [hseedEq,Function.update_idem] using hd⟩
  have hβQ : mapCoordinates Ω β∈Q := deletionHull_subset_partialHull S _ (maps_deletionHull Ω hΩ β hfirst)
  have haQ : mapCoordinates Ω a∈Q := deletionHull_subset_partialHull S _ (maps_deletionHull Ω hΩ a ha)
  have hseedδ : mapCoordinates Ω δ=Function.update seed l ((mapCoordinates Ω δ) l) := by
    have heq : seed=Function.update (mapCoordinates Ω δ) l (Ω l z) := by
      rw [← hseedMap]
      exact mapCoordinates_update Ω δ l z
    rw [heq,Function.update_idem,Function.update_eq_self]
  have hδβ : mapCoordinates Ω β=Function.update (mapCoordinates Ω δ) j ((mapCoordinates Ω β) j) := by
    have heq : mapCoordinates Ω δ=Function.update (mapCoordinates Ω β) j (Ω j c) :=
      mapCoordinates_update Ω β j c
    rw [heq,Function.update_idem,Function.update_eq_self]
  have hβa : mapCoordinates Ω a=Function.update (mapCoordinates Ω β) i ((mapCoordinates Ω a) i) := by
    have heq : mapCoordinates Ω β=Function.update (mapCoordinates Ω a) i (Ω i b) :=
      mapCoordinates_update Ω a i b
    rw [heq,Function.update_idem,Function.update_eq_self]
  refine ⟨?_,?_⟩
  · exact (Relation.ReflTransGen.single ⟨hseedQ,hδQ,l,(mapCoordinates Ω δ) l,hseedδ⟩).tail
      ⟨hδQ,hβQ,j,(mapCoordinates Ω β) j,hδβ⟩ |>.tail ⟨hβQ,haQ,i,(mapCoordinates Ω a) i,hβa⟩
  · intro q hq
    have hqi : q≠i := hq 0
    have hqj : q≠j := hq 1
    have hql : q≠l := hq 2
    have h := congrFun hseedMap q
    simpa only [mapCoordinates,Function.update_of_ne hql,Function.update_of_ne hqj,
      Function.update_of_ne hqi] using h

end ImpDichotomy.CSP.Relations.CoordinateBlocks
