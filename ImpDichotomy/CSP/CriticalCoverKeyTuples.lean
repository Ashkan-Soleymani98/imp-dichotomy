import ImpDichotomy.CSP.CriticalForkQuotients

/-!
# The actual least-cover witness is a key tuple after fork quotienting

Every point in the least strict compatible extension, outside the table,
is itself a key tuple. Preserving vectors descend through the actual
coordinate-fork congruences, so the same specified witness remains key in
the actual quotient. This retains a chosen weakening assignment rather
than replacing it by an unrelated existential key tuple.
-/

namespace ImpDichotomy.CSP.Relations

open Algebra

variable {I : Type} {A : I → Type} {k : ℕ}

theorem keyTuple_of_mem_least_extension
    (w : ∀ i,(Fin k → A i) → A i) {R S : Set (∀ i,A i)}
    (hR : IsSubuniverse (productOperation w) R)
    (hleast : ∀ T : Set (∀ i,A i),IsSubuniverse (productOperation w) T → R ⊂ T → S ⊆ T)
    {a : ∀ i,A i} (haS : a ∈ S) (haR : a ∉ R) : IsKeyTuple R a := by
  refine ⟨haR,?_⟩
  intro b hb
  apply vector_of_mem_generated_insert w hR
  apply hleast _ (isSubuniverse_generated _ _) _ haS
  apply Set.ssubset_iff_subset_ne.mpr
  refine ⟨(Set.subset_insert b R).trans (subset_generated _ _),?_⟩
  intro heq
  exact hb (heq.symm ▸ subset_generated (productOperation w) (insert b R) (Set.mem_insert b R))

theorem PreservesVector.coordinateFork [DecidableEq I]
    {R : Set (∀ i,A i)} {f : UnaryVector A} (hf : PreservesVector R f)
    (i : I) {a b : A i} (hab : (a,b) ∈ coordinateFork R i) :
    (f i a,f i b) ∈ coordinateFork R i := by
  obtain ⟨row,hrow,heq,hupdate⟩ := hab
  refine ⟨applyVector f row,hf row hrow,congrArg (f i) heq,?_⟩
  rw [← applyVector_update]
  exact hf _ hupdate

namespace CoordinateForkQuotients

variable [Fintype I] [DecidableEq I]
  (w : ∀ i,(Fin k → A i) → A i) {R : Set (∀ i,A i)}
  (hR : IsSubuniverse (productOperation w) R) (hsub : IsSubdirectRelation R)
  (hrect : IsRectangular R)

def quotientVector (f : UnaryVector A) (hf : PreservesVector R f) :
    UnaryVector (fun i => Carrier w hR hsub hrect i) := fun i =>
  Quotient.lift (fun a => Quotient.mk (congruence w hR hsub hrect i).setoid (f i a))
    (fun _ _ hab => Quotient.sound (hf.coordinateFork i hab))

omit [Fintype I] in
theorem mapTuple_applyVector (f : UnaryVector A) (hf : PreservesVector R f) (a : ∀ i,A i) :
    mapTuple w hR hsub hrect (applyVector f a)=
      applyVector (quotientVector w hR hsub hrect f hf) (mapTuple w hR hsub hrect a) := rfl

omit [Fintype I] in
theorem quotientVector_preserves (f : UnaryVector A) (hf : PreservesVector R f) :
    PreservesVector (relation w hR hsub hrect) (quotientVector w hR hsub hrect f hf) := by
  rintro q ⟨a,ha,rfl⟩
  exact ⟨applyVector f a,hf a ha,mapTuple_applyVector w hR hsub hrect f hf a⟩

theorem keyTuple_mapTuple {a : ∀ i,A i} (hkey : IsKeyTuple R a) :
    IsKeyTuple (relation w hR hsub hrect) (mapTuple w hR hsub hrect a) := by
  refine ⟨fun h => hkey.1 ((mem_relation_mapTuple_iff w hR hsub hrect a).mp h),?_⟩
  intro q hq
  obtain ⟨b,rfl⟩ := mapTuple_surjective w hR hsub hrect q
  have hb : b ∉ R := fun h => hq ⟨b,h,rfl⟩
  obtain ⟨f,hf,hba⟩ := hkey.2 b hb
  refine ⟨quotientVector w hR hsub hrect f hf,quotientVector_preserves w hR hsub hrect f hf,?_⟩
  rw [← mapTuple_applyVector,hba]

end CoordinateForkQuotients
end ImpDichotomy.CSP.Relations
