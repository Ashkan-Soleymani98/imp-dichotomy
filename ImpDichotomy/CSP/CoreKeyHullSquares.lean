import ImpDichotomy.CSP.KeyVectorImages

/-!
# Compatible key hulls and actual core square completion

The key hull is the original relation together with its key tuples. It
is compatible with every operation preserving the relation. For the
actual reduced minimum core, three occupied corners of a two-coordinate
square force the fourth corner into the key hull. This proves the local
combinatorial step behind Zhuk Lemma 7.9, rather than assuming that a
coordinate projection or a deletion hull preserves rectangularity.
-/

namespace ImpDichotomy.CSP.Relations.KeyRetracts

open Algebra

variable {I : Type} {A : I → Type}

def keyHull (R : Set (∀ i,A i)) : Set (∀ i,A i) := R ∪ {a | IsKeyTuple R a}

theorem keyHull_closed {k : ℕ} {w : ∀ i,(Fin k → A i) → A i}
    {R : Set (∀ i,A i)} (hR : IsSubuniverse (productOperation w) R) (hkey : IsKey R) :
    IsSubuniverse (productOperation w) (keyHull R) := by
  obtain ⟨α,hα⟩ := hkey
  intro rows hrows
  have hf (j : Fin k) : ∃ f : UnaryVector A,PreservesVector R f ∧ applyVector f α=rows j := by
    rcases hrows j with hj | hj
    · exact ⟨fun i _ => rows j i,fun _ _ => hj,rfl⟩
    · exact hj.2 α hα.1
  choose f hpres heq using hf
  let g : UnaryVector A := fun i x => w i (fun j => f j i x)
  have hg : PreservesVector R g := by
    intro a ha
    exact hR (fun j => applyVector (f j) a) (fun j => hpres j a ha)
  have hga : applyVector g α=productOperation w rows := by
    funext i
    apply congrArg (w i)
    funext j
    exact congrFun (heq j) i
  by_cases hout : productOperation w rows ∈ R
  · exact Or.inl hout
  · exact Or.inr (hga ▸ keyTuple_image hα hg (hga.symm ▸ hout))

theorem core_keyHull_square [Finite I] [∀ i,Finite (A i)] [DecidableEq I]
    {R : Set (∀ i,A i)} {α : ∀ i,A i} (C : VectorRetraction R α)
    (hα : IsKeyTuple R α)
    (hunique : ∀ i,∀ a ∈ R,∀ b ∈ R,(∀ l,l≠i → a l=b l) → a i=b i)
    (a : ∀ i,Carrier C i) (i j : I) (hij : i≠j) (b : Carrier C i) (c : Carrier C j)
    (hfirst : Function.update a i b ∈ keyHull (relation C))
    (hsecond : Function.update a j c ∈ keyHull (relation C))
    (hboth : Function.update (Function.update a i b) j c ∈ keyHull (relation C)) :
    a ∈ keyHull (relation C) := by
  by_contra ha
  have haR : a ∉ relation C := fun h => ha (Or.inl h)
  have haKey : ¬IsKeyTuple (relation C) a := fun h => ha (Or.inr h)
  obtain ⟨f,hf,hfa⟩ := (keyTuple_project C hα).2 a haR
  have hfk : IsKeyTuple (relation C) (applyVector f a) := hfa.symm ▸ keyTuple_project C hα
  have hinside (q : ∀ i,Carrier C i) (hq : q ∈ keyHull (relation C)) : applyVector f q ∈ relation C := by
    rcases hq with hq | hq
    · exact hf q hq
    · exact nonkey_to_key_maps_keys_inside C hα haKey hf hfk hq
  have h1 := hinside _ hfirst
  have h2 := hinside _ hsecond
  have h3 := hinside _ hboth
  have hsame (l : I) (hli : l≠i) :
      applyVector f (Function.update a j c) l=
        applyVector f (Function.update (Function.update a i b) j c) l := by
    apply congrArg (f l)
    by_cases hlj : l=j
    · subst l
      simp only [Function.update_self]
    · simp only [Function.update_of_ne hlj,Function.update_of_ne hli]
  have hid := relation_unique_completion C hunique i h2 h3 hsame
  have heq : f i (a i)=f i b := by
    simpa only [applyVector,Function.update_of_ne hij,Function.update_self] using hid
  have hfupdate : applyVector f (Function.update a i b)=applyVector f a := by
    rw [applyVector_update,← heq]
    change Function.update (applyVector f a) i ((applyVector f a) i)=applyVector f a
    exact Function.update_eq_self i _
  have hinside_a : applyVector f a ∈ relation C := hfupdate ▸ h1
  rw [hfa] at hinside_a
  exact (keyTuple_project C hα).1 hinside_a

end ImpDichotomy.CSP.Relations.KeyRetracts
