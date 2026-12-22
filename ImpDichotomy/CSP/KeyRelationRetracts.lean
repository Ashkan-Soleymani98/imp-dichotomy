import ImpDichotomy.CSP.CriticalForkQuotients
import ImpDichotomy.CSP.MinimalPolynomialRetracts
import ImpDichotomy.Algebra.FiniteFunctionIterates

/-!
# Actual finite retractions of a key relation

This is the finite minimization in Zhuk, arXiv:1501.04597v2, Lemma 7.1.
The chosen unary vector fixes the specified key tuple, preserves the
original table and is idempotent, with minimum actual tuple-image size.
The relation on its actual coordinate ranges retains the key tuple and
any unique-completion property. Its basic operation is the retracted
operation, with a proved WNU identity. No block or affine conclusion is
supplied in the record.
-/

namespace ImpDichotomy.CSP.Relations.KeyRetracts

open Algebra

variable {I : Type} {A : I → Type}

structure VectorRetraction (R : Set (∀ i,A i)) (α : ∀ i,A i) where
  map : UnaryVector A
  preserves : PreservesVector R map
  fixes : applyVector map α=α
  idempotent : ∀ i a,map i (map i a)=map i a
  minimal : ∀ f : UnaryVector A, PreservesVector R f → applyVector f α=α →
    (∀ i a,f i (f i a)=f i a) →
      (Set.range (applyVector map)).ncard ≤ (Set.range (applyVector f)).ncard

theorem exists_vectorRetraction [Finite I] [∀ i,Finite (A i)]
    (R : Set (∀ i,A i)) (α : ∀ i,A i) : Nonempty (VectorRetraction R α) := by
  classical
  let candidates : Set (UnaryVector A) := {f | PreservesVector R f ∧
    applyVector f α=α ∧ ∀ i a,f i (f i a)=f i a}
  have hne : candidates.Nonempty := ⟨fun _ => id,fun _ h => h,rfl,fun _ _ => rfl⟩
  obtain ⟨f,hf,hmin⟩ := Set.exists_min_image candidates
    (fun g => (Set.range (applyVector g)).ncard) (Set.toFinite _) hne
  exact ⟨⟨f,hf.1,hf.2.1,hf.2.2,fun g hg hfix hid => hmin g ⟨hg,hfix,hid⟩⟩⟩

variable {R : Set (∀ i,A i)} {α : ∀ i,A i} (C : VectorRetraction R α)

abbrev Carrier (i : I) := Set.range (C.map i)

def embed (a : ∀ i,Carrier C i) : ∀ i,A i := fun i => (a i).val

def project (a : ∀ i,A i) : ∀ i,Carrier C i :=
  fun i => ⟨C.map i (a i),⟨a i,rfl⟩⟩

def relation : Set (∀ i,Carrier C i) := embed C ⁻¹' R

theorem embed_project (a : ∀ i,A i) : embed C (project C a)=applyVector C.map a := rfl

theorem project_embed (a : ∀ i,Carrier C i) : project C (embed C a)=a := by
  funext i
  apply Subtype.ext
  exact fixed_of_mem_range (C.idempotent i) (a i).property

theorem project_surjective : Function.Surjective (project C) :=
  fun a => ⟨embed C a,project_embed C a⟩

theorem embed_project_key : embed C (project C α)=α := C.fixes

theorem project_mem {a : ∀ i,A i} (ha : a ∈ R) : project C a ∈ relation C := C.preserves a ha

theorem image_relation : embed C '' relation C=applyVector C.map '' R := by
  apply Set.Subset.antisymm
  · rintro a ⟨q,hq,rfl⟩
    refine ⟨embed C q,hq,?_⟩
    exact congrArg (embed C) (project_embed C q)
  · rintro a ⟨q,hq,rfl⟩
    exact ⟨project C q,project_mem C hq,rfl⟩

theorem keyTuple_project (hkey : IsKeyTuple R α) : IsKeyTuple (relation C) (project C α) := by
  refine ⟨?_,?_⟩
  · intro h
    exact hkey.1 (embed_project_key C ▸ h)
  · intro a ha
    obtain ⟨f,hf,hfa⟩ := hkey.2 (embed C a) ha
    let g : UnaryVector (fun i => ↥(Carrier C i)) :=
      fun i z => ⟨C.map i (f i z.val),⟨f i z.val,rfl⟩⟩
    refine ⟨g,?_,?_⟩
    · intro q hq
      exact C.preserves _ (hf _ hq)
    · apply funext
      intro i
      apply Subtype.ext
      exact congrArg (C.map i) (congrFun hfa i)

def operation {k : ℕ} (w : ∀ i,(Fin k → A i) → A i)
    (i : I) : (Fin k → Carrier C i) → Carrier C i :=
  polynomialRetractOperation (w i) (C.map i)

theorem operation_wnu {k : ℕ} (w : ∀ i,(Fin k → A i) → A i)
    (hw : ∀ i,IsWeakNearUnanimity (w i)) :
    ∀ i,IsWeakNearUnanimity (operation C w i) :=
  fun i => polynomialRetractOperation_wnu (C.idempotent i) (hw i)

theorem relation_closed {k : ℕ} (w : ∀ i,(Fin k → A i) → A i)
    (hR : IsSubuniverse (productOperation w) R) :
    IsSubuniverse (productOperation (operation C w)) (relation C) := by
  intro rows hrows
  exact C.preserves _ (hR (fun j => embed C (rows j)) hrows)

theorem relation_unique_completion
    (hunique : ∀ i,∀ a ∈ R,∀ b ∈ R,(∀ j,j≠i → a j=b j) → a i=b i)
    (i : I) {a b : ∀ i,Carrier C i} (ha : a ∈ relation C) (hb : b ∈ relation C)
    (hab : ∀ j,j≠i → a j=b j) : a i=b i := by
  apply Subtype.ext
  exact hunique i (embed C a) ha (embed C b) hb
    (fun j hj => congrArg Subtype.val (hab j hj))

theorem essentialTuple_project [DecidableEq I] (ha : IsEssentialTuple R α) :
    IsEssentialTuple (relation C) (project C α) := by
  refine ⟨fun h => ha.1 (embed_project_key C ▸ h),?_⟩
  intro i
  obtain ⟨b,hb⟩ := ha.2 i
  refine ⟨⟨C.map i b,⟨b,rfl⟩⟩,?_⟩
  have hmem := project_mem C hb
  have heq : project C (Function.update α i b)=
      Function.update (project C α) i ⟨C.map i b,⟨b,rfl⟩⟩ := by
    funext j
    by_cases hj : j=i
    · subst j
      apply Subtype.ext
      simp only [project,Function.update_self]
    · apply Subtype.ext
      simp only [project,Function.update_of_ne hj]
  exact heq ▸ hmem

end ImpDichotomy.CSP.Relations.KeyRetracts
