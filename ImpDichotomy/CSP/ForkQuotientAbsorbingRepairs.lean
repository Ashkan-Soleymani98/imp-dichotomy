import ImpDichotomy.CSP.OriginalBlockIntersections
import ImpDichotomy.CSP.CriticalCoverKeyTuples
import ImpDichotomy.CSP.CoordinateFibers

/-!
# Actual reduced repairs at a specified key tuple for absorbing domains

Quotient by all actual coordinate forks. The specified excluded key
tuple remains essential, and the quotient has unique completion. Its
original filled block containing that tuple is contained in the image
of an ambient absorber, since it already meets that image at the tuple's
selected coordinate. An actual repair has its quotient value in the
same block. A value from the reduced domain with that quotient value is
therefore an actual original repair by rectangularity.
-/

namespace ImpDichotomy.CSP.Relations

open Algebra CoordinateBlocks

theorem key_coordinateFiber_meets_absorber
    {n k : ℕ} {A : Fin n → Type} [∀ i,Finite (A i)]
    (w : ∀ i,(Fin k → A i) → A i) {R : Set (∀ i,A i)}
    (hw : ∀ i,IsSpecialWeakNearUnanimity (w i)) (hk : 3≤k) (hn : 3≤n)
    (hR : IsSubuniverse (productOperation w) R) (hsub : IsSubdirectRelation R)
    (hrect : IsRectangular R) (hno : NoDummy R)
    (a : ∀ i,A i) (hkey : IsKeyTuple R a) (i : Fin n) {D : Set (A i)}
    (haD : a i∈D) (hD : Absorbs (w i) Set.univ D)
    {base : A i} (hbase : base∈coordinateFiber R a i) :
    ∃ b∈D,b∈coordinateFiber R a i := by
  classical
  let v := CoordinateForkQuotients.operation w hR hsub hrect
  let Q := CoordinateForkQuotients.relation w hR hsub hrect
  let seed := CoordinateForkQuotients.mapTuple w hR hsub hrect a
  let q := (CoordinateForkQuotients.congruence w hR hsub hrect i).quotientHom
  have hv := CoordinateForkQuotients.operation_special_wnu w hR hsub hrect hw
  have hQ := CoordinateForkQuotients.relation_closed w hR hsub hrect
  have hQkey := CoordinateForkQuotients.keyTuple_mapTuple w hR hsub hrect hkey
  have hQessential := CoordinateForkQuotients.essentialTuple_mapTuple w hR hsub hrect (hkey.isEssentialTuple hno)
  have hseed : seed∈deletionHull Q := Set.mem_iInter.mpr
    (fun t => (mem_deletionCylinder_iff seed t).mpr (hQessential.2 t))
  have hDimage : Absorbs (v i) Set.univ (q '' D) := by
    have h := q.absorbs_image hD
    rw [Set.image_univ_of_surjective
      (CoordinateForkQuotients.congruence w hR hsub hrect i).quotientHom_surjective] at h
    exact h
  have hhit : (coordinateImage (deletionHull Q) seed i ∩ q '' D).Nonempty := by
    exact ⟨seed i,⟨seed,.refl,rfl⟩,⟨a i,haD,rfl⟩⟩
  have hblock := original_block_subset_absorber_of_inter v hv hk hn hQ hQkey hQessential
    (fun t u hu z hz hrest => CoordinateForkQuotients.relation_unique_completion w hR hsub hrect t hu hz hrest)
    seed hseed i hDimage hhit
  have hrepair : Function.update seed i (q base)∈Q := by
    change Function.update (CoordinateForkQuotients.mapTuple w hR hsub hrect a) i
      (Quotient.mk (CoordinateForkQuotients.congruence w hR hsub hrect i).setoid base)∈Q
    rw [← CoordinateForkQuotients.mapTuple_update w hR hsub hrect]
    exact ⟨Function.update a i base,hbase,rfl⟩
  have hin : q base∈coordinateImage (deletionHull Q) seed i :=
    ⟨Function.update seed i (q base),
      Relation.ReflTransGen.single ⟨hseed,subset_deletionHull Q hrepair,i,q base,rfl⟩,
      Function.update_self _ _ _⟩
  obtain ⟨b,hb,hbeq⟩ := hblock hin
  have hfork : (base,b)∈coordinateFork R i := Quotient.exact hbeq.symm
  have hrow := hrect i (Function.update a i base) hbase b (by
    simpa only [Function.update_self] using hfork)
  exact ⟨b,hb,by simpa only [coordinateFiber,Function.update_idem] using hrow⟩

theorem key_fixed_repair_of_absorber
    {n k : ℕ} {A : Fin n → Type} [∀ i,Finite (A i)]
    (w : ∀ i,(Fin k → A i) → A i) {R : Set (∀ i,A i)}
    (hw : ∀ i,IsSpecialWeakNearUnanimity (w i)) (hk : 3≤k) (hn : 3≤n)
    (hR : IsSubuniverse (productOperation w) R) (hsub : IsSubdirectRelation R)
    (hrect : IsRectangular R) (hno : NoDummy R)
    (a : ∀ i,A i) (hkey : IsKeyTuple R a) (i : Fin n) {D : Set (A i)}
    (haD : a i∈D) (hD : Absorbs (w i) Set.univ D)
    {δ : Set (A i × A i)} (hstable : StableBinary (coordinateFork R i) δ)
    (hcoord : a∈coordinateExtension R i δ) :
    ∃ b∈D,b∈coordinateFiber R a i ∧ (a i,b)∈δ := by
  obtain ⟨base,hbase,hpair⟩ := hcoord
  obtain ⟨b,hb,hrepair⟩ := key_coordinateFiber_meets_absorber w hw hk hn hR hsub hrect hno
    a hkey i haD hD hbase
  exact ⟨b,hb,hrepair,coordinateFiber_cover_pair a i hstable hbase hpair hrepair⟩

end ImpDichotomy.CSP.Relations
