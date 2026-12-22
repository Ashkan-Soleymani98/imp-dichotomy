import ImpDichotomy.CSP.CoreKeyHullSquares

/-!
# Cartesian components from literal coordinate-square completion

Paths change one actual coordinate at a time and remain inside the given
relation. A square-completion argument transports a coordinate update
backwards along such a path. Finite induction then proves that each
component is exactly the product of its actual coordinate images.
No product decomposition or coordinate-extension principle is assumed.
-/

namespace ImpDichotomy.CSP.Relations.CoordinateBlocks

variable {I : Type} {A : I → Type} [DecidableEq I]

def SquareComplete (Q : Set (∀ i,A i)) : Prop :=
  ∀ a : ∀ i,A i,∀ i j : I,i≠j → ∀ b : A i,∀ c : A j,
    Function.update a i b ∈ Q → Function.update a j c ∈ Q →
    Function.update (Function.update a i b) j c ∈ Q → a ∈ Q

def Step (Q : Set (∀ i,A i)) (a b : ∀ i,A i) : Prop :=
  a ∈ Q ∧ b ∈ Q ∧ ∃ i : I,∃ x : A i,b=Function.update a i x

abbrev Reaches (Q : Set (∀ i,A i)) := Relation.ReflTransGen (Step Q)

theorem step_symm (Q : Set (∀ i,A i)) : Symmetric (Step Q) := by
  rintro a b ⟨ha,hb,i,x,rfl⟩
  refine ⟨hb,ha,i,a i,?_⟩
  rw [Function.update_idem,Function.update_eq_self]

theorem reaches_symm (Q : Set (∀ i,A i)) : Symmetric (Reaches Q) :=
  Relation.ReflTransGen.symmetric (step_symm Q)

theorem reaches_mem {Q : Set (∀ i,A i)} {a b : ∀ i,A i} (ha : a ∈ Q) (hab : Reaches Q a b) : b ∈ Q := by
  induction hab with
  | refl => exact ha
  | tail _ hbc _ => exact hbc.2.1

theorem update_mem_of_step {Q : Set (∀ i,A i)} (hQ : SquareComplete Q)
    {a b : ∀ i,A i} (hab : Step Q a b) (i : I) (x : A i)
    (hbx : Function.update b i x ∈ Q) : Function.update a i x ∈ Q := by
  obtain ⟨ha,hb,j,y,rfl⟩ := hab
  by_cases hji : j=i
  · subst j
    simpa only [Function.update_idem] using hbx
  · apply hQ (Function.update a i x) i j (Ne.symm hji) (a i) y
    · simpa only [Function.update_idem,Function.update_eq_self] using ha
    · rwa [Function.update_comm (Ne.symm hji)]
    · simpa only [Function.update_idem,Function.update_eq_self] using hb

theorem update_mem_of_reaches {Q : Set (∀ i,A i)} (hQ : SquareComplete Q)
    {a b : ∀ i,A i} (hab : Reaches Q a b) (i : I) (x : A i)
    (hbx : Function.update b i x ∈ Q) : Function.update a i x ∈ Q := by
  induction hab with
  | refl => exact hbx
  | tail _ hbc ih => exact ih (update_mem_of_step hQ hbc i x hbx)

theorem reaches_coordinate_update {Q : Set (∀ i,A i)} (hQ : SquareComplete Q)
    {a b : ∀ i,A i} (ha : a ∈ Q) (hab : Reaches Q a b) (i : I) :
    Reaches Q a (Function.update a i (b i)) := by
  have hb : Function.update b i (b i) ∈ Q := by
    rw [Function.update_eq_self]
    exact reaches_mem ha hab
  have hupdate := update_mem_of_reaches hQ hab i (b i) hb
  exact Relation.ReflTransGen.single ⟨ha,hupdate,i,b i,rfl⟩

private def partialTuple (S : Finset I) (a b : ∀ i,A i) : ∀ i,A i :=
  fun i => if i ∈ S then b i else a i

theorem reaches_iff_coordinate_images [Fintype I] {Q : Set (∀ i,A i)} (hQ : SquareComplete Q)
    {a b : ∀ i,A i} (ha : a ∈ Q) :
    Reaches Q a b ↔ ∀ i : I,∃ c : ∀ i,A i,Reaches Q a c ∧ c i=b i := by
  constructor
  · exact fun hab i => ⟨b,hab,rfl⟩
  · intro himages
    have hpartial : ∀ S : Finset I,Reaches Q a (partialTuple S a b) := by
      intro S
      induction S using Finset.induction_on with
      | empty =>
        have heq : partialTuple ∅ a b=a := by funext i; exact if_neg (Finset.notMem_empty i)
        exact heq.symm ▸ Relation.ReflTransGen.refl
      | @insert i S hi ih =>
        obtain ⟨c,hc,hci⟩ := himages i
        have hcur : partialTuple S a b ∈ Q := reaches_mem ha ih
        have hpath : Reaches Q (partialTuple S a b) c := (reaches_symm Q ih).trans hc
        have hnew := reaches_coordinate_update hQ hcur hpath i
        rw [hci] at hnew
        have heq : partialTuple (insert i S) a b=Function.update (partialTuple S a b) i (b i) := by
          funext j
          by_cases hji : j=i
          · subst j
            simp only [partialTuple,Finset.mem_insert_self,if_true,Function.update_self]
          · simp only [partialTuple,Finset.mem_insert,hji,false_or,Function.update_of_ne hji]
        exact heq.symm ▸ ih.trans hnew
    have heq : partialTuple Finset.univ a b=b := by
      funext i
      exact if_pos (Finset.mem_univ i)
    exact heq ▸ hpartial Finset.univ

def coordinateImage (Q : Set (∀ i,A i)) (a : ∀ i,A i) (i : I) : Set (A i) :=
  {x | ∃ b : ∀ i,A i,Reaches Q a b ∧ b i=x}

theorem component_eq_product [Fintype I] {Q : Set (∀ i,A i)} (hQ : SquareComplete Q)
    (a : ∀ i,A i) (ha : a ∈ Q) :
    {b | Reaches Q a b}={b | ∀ i,b i ∈ coordinateImage Q a i} := by
  ext b
  exact reaches_iff_coordinate_images hQ ha

end ImpDichotomy.CSP.Relations.CoordinateBlocks
