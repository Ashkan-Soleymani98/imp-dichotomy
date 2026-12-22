import ImpDichotomy.CSP.PolynomialContextRelations

/-!
# Excluding polynomially complete coordinates in original key relations

Polynomial completeness first forces a whole original coordinate carrier
into one actual filled component, using the compatible common-context
relation. Only after that global conclusion do we use the actual block
sum isomorphism. In particular, this does not assert that a PC algebra
has no proper affine subalgebra.
-/

namespace ImpDichotomy.CSP.Relations.CoordinateBlocks

open Algebra

theorem exists_full_filled_block_of_polynomiallyComplete
    {I : Type} {A : I → Type} [DecidableEq I] {k : ℕ}
    (w : ∀ i,(Fin k → A i) → A i) {R : Set (∀ i,A i)}
    (hR : IsSubuniverse (productOperation w) R) (hsub : IsSubdirectRelation R)
    (i : I) [Finite (A i)] (hpc : PolynomiallyComplete (w i))
    {context : ∀ i,A i} (hcontext : context ∈ deletionHull R)
    (b : A i) (hb : Function.update context i b ∈ deletionHull R)
    (hne : context i ≠ b) :
    ∃ seed : ∀ i,A i,seed ∈ deletionHull R ∧
      coordinateImage (deletionHull R) seed i=Set.univ := by
  classical
  letI := Fintype.ofFinite (A i)
  let e := Fintype.equivFin (A i)
  have hfull := polynomiallyComplete_commonHullContext_full (m := Fintype.card (A i))
    w hR hsub i hpc hcontext b hb hne
  have hvalues : (fun p => e.symm p) ∈ commonHullContext R i (Fintype.card (A i)) := by
    rw [hfull]
    trivial
  obtain ⟨seed,hseed,hupdate⟩ := hvalues
  refine ⟨seed,hseed,Set.eq_univ_of_forall fun x => ?_⟩
  have hx : Function.update seed i x ∈ deletionHull R := by
    simpa only [Equiv.symm_apply_apply] using hupdate (e x)
  exact ⟨Function.update seed i x,
    Relation.ReflTransGen.single ⟨hseed,hx,i,x,rfl⟩,Function.update_self _ _ _⟩

theorem original_key_coordinate_not_polynomiallyComplete
    {n k : ℕ} {A : Fin n → Type} [∀ i,Finite (A i)]
    {R : Set (∀ i,A i)} {α : ∀ i,A i}
    (w : ∀ i,(Fin k → A i) → A i) (hw : ∀ i,IsSpecialWeakNearUnanimity (w i))
    (hk : 3 ≤ k) (hn : 3 ≤ n) (hR : IsSubuniverse (productOperation w) R)
    (hsub : IsSubdirectRelation R) (hα : IsKeyTuple R α)
    (hαessential : IsEssentialTuple R α)
    (hunique : ∀ i,∀ a ∈ R,∀ b ∈ R,(∀ l,l≠i → a l=b l) → a i=b i)
    (i : Fin n) : ¬PolynomiallyComplete (w i) := by
  classical
  intro hpc
  obtain ⟨b,hb⟩ := hαessential.2 i
  have hne : α i ≠ b := by
    intro heq
    rw [← heq,Function.update_eq_self] at hb
    exact hαessential.1 hb
  have hαHull : α ∈ deletionHull R := Set.mem_iInter.mpr
    (fun j => (mem_deletionCylinder_iff α j).mpr (hαessential.2 j))
  obtain ⟨seed,hseed,hfull⟩ := exists_full_filled_block_of_polynomiallyComplete w hR hsub i
    hpc hαHull b (subset_deletionHull R hb) hne
  obtain ⟨group,f,hf⟩ := original_filled_block_sum_homomorphisms w hw hk hn hR hα
    hαessential hunique seed hseed i
  letI := group
  let inclusion : OperationHom (filledBlockOperation w hR (fun j => (hw j).1.1) seed hseed i)
      (w i) := ⟨Subtype.val,fun _ => rfl⟩
  have hsurj : Function.Surjective inclusion := by
    intro x
    exact ⟨⟨x,by rw [hfull]; trivial⟩,rfl⟩
  have hbij : Function.Bijective inclusion := ⟨Subtype.val_injective,hsurj⟩
  letI : Nontrivial (A i) := ⟨⟨α i,b,hne⟩⟩
  letI : Nontrivial (FilledBlockCarrier R seed i) := Function.Surjective.nontrivial hsurj
  have hpcBlock := hpc.of_surjective (inclusion.inverseOfBijective hbij)
    (inclusion.inverseOfBijective_surjective hbij)
  have hpcSum := hpcBlock.of_surjective (f i) (hf i).2
  exact sumOperation_not_polynomiallyComplete_addGroup hpcSum

end ImpDichotomy.CSP.Relations.CoordinateBlocks
