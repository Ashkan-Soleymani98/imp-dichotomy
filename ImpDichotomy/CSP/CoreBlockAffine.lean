import ImpDichotomy.CSP.HeterogeneousRichAffine

/-!
# Affine representation of the actual reduced-core block

This adapter constructs the rich relation from the minimum retract and
the proved literal coordinate component. No rich-relation, block closure,
coordinate-equivalence or affine-representation premise is supplied.
The output group is on one actual block coordinate, with exact coordinate
equivalences describing the actual block table by one sum equation.
-/

namespace ImpDichotomy.CSP.Relations.CoordinateBlocks

open Algebra KeyRetracts
open scoped BigOperators

variable {I : Type} {A : I → Type} [DecidableEq I]

theorem blockCarrier_nontrivial_of_key {R : Set (∀ i,A i)} (seed : ∀ i,A i)
    (hkey : IsKeyTuple R seed) (hno : NoDummy R) (i : I) : Nontrivial (BlockCarrier R seed i) := by
  obtain ⟨b,hb⟩ := (hkey.isEssentialTuple hno).2 i
  have hseed : seed i ∈ coordinateImage (keyHull R) seed i := ⟨seed,Relation.ReflTransGen.refl,rfl⟩
  have hbdomain : b ∈ coordinateImage (keyHull R) seed i :=
    ⟨Function.update seed i b,Relation.ReflTransGen.single
      ⟨Or.inr hkey,Or.inl hb,i,b,rfl⟩,Function.update_self _ _ _⟩
  refine ⟨⟨⟨seed i,hseed⟩,⟨b,hbdomain⟩,?_⟩⟩
  intro heq
  have hval := congrArg Subtype.val heq
  change seed i=b at hval
  apply hkey.1
  rw [← hval,Function.update_eq_self] at hb
  exact hb

theorem core_block_affine_representation {n k : ℕ} {A : Fin n → Type} [∀ i,Finite (A i)]
    {R : Set (∀ i,A i)} {α : ∀ i,A i} (C : VectorRetraction R α)
    (w : ∀ i,(Fin k → A i) → A i) (hw : ∀ i,IsWeakNearUnanimity (w i))
    (hk : 3≤k) (hn : 3≤n) (hR : IsSubuniverse (productOperation w) R)
    (hα : IsKeyTuple R α) (hαessential : IsEssentialTuple R α)
    (hunique : ∀ i,∀ a ∈ R,∀ b ∈ R,(∀ l,l≠i → a l=b l) → a i=b i)
    (seed : ∀ i,KeyRetracts.Carrier C i) (hseed : IsKeyTuple (KeyRetracts.relation C) seed)
    (ref : Fin n) :
    ∃ group : AddCommGroup (BlockCarrier (KeyRetracts.relation C) seed ref),letI := group;
      ∃ coordinate : ∀ i,BlockCarrier (KeyRetracts.relation C) seed i ≃
        BlockCarrier (KeyRetracts.relation C) seed ref,
        ∀ a : ∀ i,BlockCarrier (KeyRetracts.relation C) seed i,
          a ∈ blockRelation (KeyRetracts.relation C) seed ↔ (∑ i,coordinate i (a i))=0 := by
  let cw := KeyRetracts.operation C w
  have hcclosed := KeyRetracts.relation_closed C w hR
  have hckey : IsKey (KeyRetracts.relation C) := ⟨project C α,keyTuple_project C hα⟩
  have hcwnu := KeyRetracts.operation_wnu C w hw
  let bw := blockOperation cw hcclosed hckey (fun i => (hcwnu i).1) seed (Or.inr hseed)
  have hbclosed := blockRelation_closed cw hcclosed hckey (fun i => (hcwnu i).1) seed (Or.inr hseed)
  have hbwnu := blockOperation_wnu cw hcclosed hckey hcwnu seed (Or.inr hseed)
  have hbrich := core_block_stronglyRich C hα hαessential hunique seed (Or.inr hseed)
  let base : ∀ i,BlockCarrier (KeyRetracts.relation C) seed i :=
    fun i => ⟨seed i,⟨seed,Relation.ReflTransGen.refl,rfl⟩⟩
  obtain ⟨group,_hpara,coordinate,heq⟩ := heterogeneous_stronglyRich_wnu_affine_representation
    bw hbwnu hk hn hbrich hbclosed base ref
  exact ⟨group,coordinate,heq⟩

end ImpDichotomy.CSP.Relations.CoordinateBlocks
