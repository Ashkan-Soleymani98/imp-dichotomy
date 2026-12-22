import ImpDichotomy.CSP.KeyRelationRetracts

/-!
# Key-tuple preservers on the actual minimum retract

A preserving unary vector fixing the retained tuple is surjective on the
actual finite retract. The proof constructs a positive idempotent iterate
of its literal lift to the original carrier and applies the proved
minimum-image property. Consequently every preserver taking the retained
key tuple outside the relation is bijective, including coordinatewise.
This is the finite-core argument used in arXiv:1501.04597v2, Lemma 7.2(5).
-/

namespace ImpDichotomy.CSP.Relations.KeyRetracts

open Algebra

variable {I : Type} {A : I → Type} {R : Set (∀ i,A i)} {α : ∀ i,A i}

def iterateVector (f : UnaryVector A) : ℕ → UnaryVector A
  | 0 => fun _ => id
  | n+1 => fun i x => f i (iterateVector f n i x)

theorem applyVector_iterate (f : UnaryVector A) (n : ℕ) (a : ∀ i,A i) :
    applyVector (iterateVector f n) a=(applyVector f)^[n] a := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change applyVector f (applyVector (iterateVector f n) a)=_
    rw [ih,Function.iterate_succ_apply']

theorem iterateVector_preserves {f : UnaryVector A} (hf : PreservesVector R f) (n : ℕ) :
    PreservesVector R (iterateVector f n) := by
  intro a ha
  induction n with
  | zero => exact ha
  | succ n ih => exact hf _ ih

theorem iterateVector_fixes {f : UnaryVector A} (hf : applyVector f α=α) (n : ℕ) :
    applyVector (iterateVector f n) α=α := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change applyVector f (applyVector (iterateVector f n) α)=α
    rw [ih,hf]

theorem iterateVector_range_subset {f : UnaryVector A} {n : ℕ} (hn : 0<n) :
    Set.range (applyVector (iterateVector f n)) ⊆ Set.range (applyVector f) := by
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_zero_of_lt hn)
  rintro a ⟨b,rfl⟩
  exact ⟨applyVector (iterateVector f n) b,rfl⟩

theorem exists_idempotent_iterateVector [Finite I] [∀ i,Finite (A i)]
    (base : ∀ i,A i) (f : UnaryVector A) :
    ∃ n : ℕ,0<n ∧ ∀ i a,iterateVector f n i (iterateVector f n i a)=iterateVector f n i a := by
  classical
  letI := Fintype.ofFinite (∀ i,A i)
  obtain ⟨n,hn,hid⟩ := exists_uniform_idempotent_iterate (D := ∀ i,A i)
  have ht (a : ∀ i,A i) :
      applyVector (iterateVector f n) (applyVector (iterateVector f n) a)=
        applyVector (iterateVector f n) a := by
    simpa only [applyVector_iterate] using hid (applyVector f) a
  refine ⟨n,hn,?_⟩
  intro i a
  have h := congrFun (ht (Function.update base i a)) i
  simpa only [applyVector,Function.update_self] using h

variable (C : VectorRetraction R α)

def liftVector (g : UnaryVector (fun i => ↥(Carrier C i))) : UnaryVector A :=
  fun i a => (g i ⟨C.map i a,⟨a,rfl⟩⟩).val

theorem liftVector_preserves {g : UnaryVector (fun i => ↥(Carrier C i))}
    (hg : PreservesVector (relation C) g) : PreservesVector R (liftVector C g) := by
  intro a ha
  exact hg _ (project_mem C ha)

theorem liftVector_fixes {g : UnaryVector (fun i => ↥(Carrier C i))}
    (hg : applyVector g (project C α)=project C α) : applyVector (liftVector C g) α=α := by
  change embed C (applyVector g (project C α))=α
  rw [hg,embed_project_key]

theorem liftVector_range_subset (g : UnaryVector (fun i => ↥(Carrier C i))) :
    Set.range (applyVector (liftVector C g)) ⊆ Set.range (applyVector C.map) := by
  rintro a ⟨b,rfl⟩
  refine ⟨applyVector (liftVector C g) b,?_⟩
  funext i
  exact fixed_of_mem_range (C.idempotent i) (g i (project C b i)).property

theorem fixing_preserver_surjective [Finite I] [∀ i,Finite (A i)]
    {g : UnaryVector (fun i => ↥(Carrier C i))} (hg : PreservesVector (relation C) g)
    (hfix : applyVector g (project C α)=project C α) : Function.Surjective (applyVector g) := by
  classical
  let f := liftVector C g
  obtain ⟨n,hn,hid⟩ := exists_idempotent_iterateVector α f
  have hfrange := iterateVector_range_subset (f := f) hn
  have hrange : Set.range (applyVector (iterateVector f n))=Set.range (applyVector C.map) :=
    Set.eq_of_subset_of_ncard_le (hfrange.trans (liftVector_range_subset C g))
      (C.minimal _ (iterateVector_preserves (liftVector_preserves C hg) n)
        (iterateVector_fixes (liftVector_fixes C hfix) n) hid)
  intro a
  have ha : embed C a ∈ Set.range (applyVector C.map) := by
    exact ⟨embed C a,congrArg (embed C) (project_embed C a)⟩
  rw [← hrange] at ha
  obtain ⟨b,hb⟩ := hfrange ha
  refine ⟨project C b,?_⟩
  funext i
  exact Subtype.ext (congrFun hb i)

theorem key_preserver_bijective [Finite I] [∀ i,Finite (A i)]
    (hkey : IsKeyTuple R α) {g : UnaryVector (fun i => ↥(Carrier C i))}
    (hg : PreservesVector (relation C) g)
    (hout : applyVector g (project C α) ∉ relation C) : Function.Bijective (applyVector g) := by
  obtain ⟨f,hf,hback⟩ := (keyTuple_project C hkey).2 _ hout
  let fg : UnaryVector (fun i => ↥(Carrier C i)) := fun i a => f i (g i a)
  have hfg : PreservesVector (relation C) fg := fun a ha => hf _ (hg a ha)
  have hsurj := fixing_preserver_surjective C hfg hback
  have hinj : Function.Injective (applyVector fg) := Finite.injective_iff_surjective.mpr hsurj
  have hginj : Function.Injective (applyVector g) := by
    intro a b hab
    exact hinj (congrArg (applyVector f) hab)
  exact ⟨hginj,Finite.surjective_of_injective hginj⟩

theorem coordinate_bijective_of_vector_bijective [DecidableEq I]
    (base : ∀ i,A i) {f : UnaryVector A} (hf : Function.Bijective (applyVector f)) (i : I) :
    Function.Bijective (f i) := by
  constructor
  · intro a b hab
    have hsame : applyVector f (Function.update base i a)=applyVector f (Function.update base i b) := by
      funext j
      by_cases hj : j=i
      · subst j
        simpa only [applyVector,Function.update_self] using hab
      · simp only [applyVector,Function.update_of_ne hj]
    have h := congrFun (hf.1 hsame) i
    simpa only [Function.update_self] using h
  · intro a
    obtain ⟨b,hb⟩ := hf.2 (Function.update base i a)
    exact ⟨b i,by simpa only [applyVector,Function.update_self] using congrFun hb i⟩

theorem key_preserver_coordinate_bijective [Finite I] [∀ i,Finite (A i)]
    (hkey : IsKeyTuple R α) {g : UnaryVector (fun i => ↥(Carrier C i))}
    (hg : PreservesVector (relation C) g)
    (hout : applyVector g (project C α) ∉ relation C) (i : I) : Function.Bijective (g i) := by
  classical
  exact coordinate_bijective_of_vector_bijective (project C α)
    (key_preserver_bijective C hkey hg hout) i

end ImpDichotomy.CSP.Relations.KeyRetracts
