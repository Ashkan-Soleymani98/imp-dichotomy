import ImpDichotomy.CSP.CoordinateBlockAlgebras

/-!
# Actual strongly-rich blocks of reduced minimum key cores

The coordinate domains are the literal images of a Hamming component of
the key hull. Square completion proves their product equals that component.
Every tuple is then either an actual row or a key tuple; essentiality
supplies a completion remaining in the same component. Reduced uniqueness
proves that completion unique. Component subalgebras and compatibility
are proved for the actual idempotent retracted operation.
-/

namespace ImpDichotomy.CSP.Relations.CoordinateBlocks

open Algebra KeyRetracts

variable {I : Type} {A : I → Type} [DecidableEq I]

def StronglyRich (R : Set (∀ i,A i)) : Prop :=
  ∀ a : ∀ i,A i,∀ i : I,∃! b : A i,Function.update a i b ∈ R

abbrev BlockCarrier (R : Set (∀ i,A i)) (seed : ∀ i,A i) (i : I) :=
  ↥(coordinateImage (keyHull R) seed i)

def blockEmbed {R : Set (∀ i,A i)} {seed : ∀ i,A i}
    (a : ∀ i,BlockCarrier R seed i) : ∀ i,A i := fun i => (a i).val

def blockRelation (R : Set (∀ i,A i)) (seed : ∀ i,A i) : Set (∀ i,BlockCarrier R seed i) :=
  blockEmbed ⁻¹' R

theorem blockEmbed_update {R : Set (∀ i,A i)} {seed : ∀ i,A i}
    (a : ∀ i,BlockCarrier R seed i) (i : I) (b : BlockCarrier R seed i) :
    blockEmbed (Function.update a i b)=Function.update (blockEmbed a) i b.val := by
  funext j
  by_cases hji : j=i
  · subst j
    simp only [blockEmbed,Function.update_self]
  · simp only [blockEmbed,Function.update_of_ne hji]

theorem block_stronglyRich [Fintype I] {R : Set (∀ i,A i)}
    (hQ : SquareComplete (keyHull R)) (hno : NoDummy R)
    (hunique : ∀ i,∀ a ∈ R,∀ b ∈ R,(∀ l,l≠i → a l=b l) → a i=b i)
    (seed : ∀ i,A i) (hseed : seed ∈ keyHull R) : StronglyRich (blockRelation R seed) := by
  intro a i
  have hpath : Reaches (keyHull R) seed (blockEmbed a) := by
    apply (reaches_iff_coordinate_images hQ hseed).mpr
    exact fun j => (a j).property
  have haQ := reaches_mem hseed hpath
  have hcompletion : ∃ b : A i,Function.update (blockEmbed a) i b ∈ R := by
    rcases haQ with haR | haKey
    · refine ⟨(a i).val,?_⟩
      change Function.update (blockEmbed a) i ((blockEmbed a) i) ∈ R
      rw [Function.update_eq_self]
      exact haR
    · exact (haKey.isEssentialTuple hno).2 i
  obtain ⟨b,hb⟩ := hcompletion
  have hbdomain : b ∈ coordinateImage (keyHull R) seed i := by
    refine ⟨Function.update (blockEmbed a) i b,?_,Function.update_self _ _ _⟩
    exact hpath.tail ⟨haQ,Or.inl hb,i,b,rfl⟩
  let b' : BlockCarrier R seed i := ⟨b,hbdomain⟩
  refine ⟨b',?_,?_⟩
  · change blockEmbed (Function.update a i b') ∈ R
    rw [blockEmbed_update]
    exact hb
  · intro c hc
    change blockEmbed (Function.update a i c) ∈ R at hc
    rw [blockEmbed_update] at hc
    apply Subtype.ext
    have h := hunique i _ hc _ hb (fun j hj => by simp only [Function.update_of_ne hj])
    simpa only [Function.update_self] using h

def blockOperation {k : ℕ} (w : ∀ i,(Fin k → A i) → A i)
    {R : Set (∀ i,A i)} (hR : IsSubuniverse (productOperation w) R) (hkey : IsKey R)
    (hw : ∀ i,IsIdempotent (w i)) (seed : ∀ i,A i) (hseed : seed ∈ keyHull R) (i : I) :
    (Fin k → BlockCarrier R seed i) → BlockCarrier R seed i :=
  restrictedOperation (coordinateImage_closed w (keyHull_closed hR hkey) hw seed hseed i)

theorem blockRelation_closed {k : ℕ} (w : ∀ i,(Fin k → A i) → A i)
    {R : Set (∀ i,A i)} (hR : IsSubuniverse (productOperation w) R) (hkey : IsKey R)
    (hw : ∀ i,IsIdempotent (w i)) (seed : ∀ i,A i) (hseed : seed ∈ keyHull R) :
    IsSubuniverse (productOperation (blockOperation w hR hkey hw seed hseed)) (blockRelation R seed) := by
  intro rows hrows
  exact hR (fun j => blockEmbed (rows j)) hrows

theorem blockOperation_wnu {k : ℕ} (w : ∀ i,(Fin k → A i) → A i)
    {R : Set (∀ i,A i)} (hR : IsSubuniverse (productOperation w) R) (hkey : IsKey R)
    (hw : ∀ i,IsWeakNearUnanimity (w i)) (seed : ∀ i,A i) (hseed : seed ∈ keyHull R) :
    ∀ i,IsWeakNearUnanimity (blockOperation w hR hkey (fun j => (hw j).1) seed hseed i) := by
  intro i
  exact restrictedOperation_isWeakNearUnanimity
    (coordinateImage_closed w (keyHull_closed hR hkey) (fun j => (hw j).1) seed hseed i) (hw i)

theorem core_block_stronglyRich [Fintype I] [∀ i,Finite (A i)]
    {R : Set (∀ i,A i)} {α : ∀ i,A i} (C : VectorRetraction R α)
    (hα : IsKeyTuple R α) (hαessential : IsEssentialTuple R α)
    (hunique : ∀ i,∀ a ∈ R,∀ b ∈ R,(∀ l,l≠i → a l=b l) → a i=b i)
    (seed : ∀ i,KeyRetracts.Carrier C i) (hseed : seed ∈ keyHull (KeyRetracts.relation C)) :
    StronglyRich (blockRelation (KeyRetracts.relation C) seed) := by
  apply block_stronglyRich (core_keyHull_square C hα hunique)
  · exact (isEssential_iff_exists_essentialTuple.mpr ⟨project C α,essentialTuple_project C hαessential⟩).noDummy
  · intro i a ha b hb hab
    exact KeyRetracts.relation_unique_completion C hunique i ha hb hab
  · exact hseed

end ImpDichotomy.CSP.Relations.CoordinateBlocks
