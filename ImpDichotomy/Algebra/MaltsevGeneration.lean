import ImpDichotomy.Algebra.Subalgebras
import ImpDichotomy.Reconstruction.Indicators

/-! # Generation by prefix forks in Mal'tsev relations (Supplement A.2) -/

namespace ImpDichotomy.Algebra

open Reconstruction
open scoped Classical

variable {D : Type}

def IsMaltsev (m : (Fin 3 → D) → D) : Prop :=
  (∀ a b,m ![a,b,b]=a) ∧ (∀ a b,m ![b,b,a]=a)

theorem IsMaltsev.isIdempotent {m : (Fin 3 → D) → D} (hm : IsMaltsev m) : IsIdempotent m := by
  intro a
  have h : (fun _ : Fin 3 => a)=![a,a,a] := by funext i; fin_cases i <;> rfl
  rw [h]
  exact hm.1 a a

theorem IsMaltsev.isTaylor {m : (Fin 3 → D) → D} (hm : IsMaltsev m) : IsTaylor m := by
  refine ⟨hm.isIdempotent,?_⟩
  intro i
  fin_cases i
  · refine ⟨fun _ => false,![true,true,false],rfl,rfl,?_⟩
    intro x y
    have h : (fun j => if (![true,true,false] : Fin 3 → Bool) j then y else x)=![y,y,x] := by
      funext j; fin_cases j <;> rfl
    simp only [Bool.false_eq_true,↓reduceIte]
    rw [hm.isIdempotent,h]
    exact (hm.2 x y).symm
  · refine ⟨fun _ => false,![false,true,true],rfl,rfl,?_⟩
    intro x y
    have h : (fun j => if (![false,true,true] : Fin 3 → Bool) j then y else x)=![x,y,y] := by
      funext j; fin_cases j <;> rfl
    simp only [Bool.false_eq_true,↓reduceIte]
    rw [hm.isIdempotent,h]
    exact (hm.1 x y).symm
  · refine ⟨fun _ => false,![false,true,true],rfl,rfl,?_⟩
    intro x y
    have h : (fun j => if (![false,true,true] : Fin 3 → Bool) j then y else x)=![x,y,y] := by
      funext j; fin_cases j <;> rfl
    simp only [Bool.false_eq_true,↓reduceIte]
    rw [hm.isIdempotent,h]
    exact (hm.1 x y).symm

def PrefixFork {n : ℕ} (R : Set (Fin n → D)) (i : Fin n) (a b : D) : Prop :=
  ∃ φ∈R,∃ ψ∈R,(∀ j : Fin n,j.val < i.val → φ j=ψ j) ∧ φ i=a ∧ ψ i=b

def CoversPrefixForks {n : ℕ} (R G : Set (Fin n → D)) : Prop :=
  ∀ (i : Fin n) (a b : D),PrefixFork R i a b →
    ∃ φ∈G,∃ ψ∈G,(∀ j : Fin n,j.val < i.val → φ j=ψ j) ∧ φ i=a ∧ ψ i=b

theorem coordinatewise_three_apply {X : Type} (m : (Fin 3 → D) → D)
    (φ ψ χ : X → D) (x : X) : coordinatewise m ![φ,ψ,χ] x=m ![φ x,ψ x,χ x] := by
  apply congrArg m
  funext i
  fin_cases i <;> rfl

theorem generated_eq_of_prefix_forks_nonempty {n : ℕ} (m : (Fin 3 → D) → D) (hm : IsMaltsev m)
    (R G : Set (Fin n → D)) (hR : IsSubuniverse (coordinatewise m) R) (hG : G⊆R)
    (hne : G.Nonempty) (hforks : CoversPrefixForks R G) :
    generated (coordinatewise m) G=R := by
  apply Set.Subset.antisymm (generated_le hR hG)
  intro φ hφ
  obtain ⟨g,hg⟩ := hne
  have hsub : generated (coordinatewise m) G⊆R := generated_le hR hG
  have hclosed := isSubuniverse_generated (coordinatewise m) G
  have hbuild (r : ℕ) (hr : r≤n) : ∃ ψ∈generated (coordinatewise m) G,
      ∀ j : Fin n,j.val<r → ψ j=φ j := by
    induction r with
    | zero => exact ⟨g,subset_generated _ _ hg,by intro j hj; omega⟩
    | succ r ih =>
      have hrn : r<n := by omega
      let i : Fin n := ⟨r,hrn⟩
      obtain ⟨ψ,hψ,hprefix⟩ := ih (by omega)
      have hfork : PrefixFork R i (ψ i) (φ i) :=
        ⟨ψ,hsub hψ,φ,hφ,hprefix,rfl,rfl⟩
      obtain ⟨u,hu,v,hv,hbefore,huval,hvval⟩ := hforks i (ψ i) (φ i) hfork
      let χ := coordinatewise m ![ψ,u,v]
      have hχ : χ∈generated (coordinatewise m) G := hclosed ![ψ,u,v] (by
        intro j
        fin_cases j
        · exact hψ
        · exact subset_generated _ _ hu
        · exact subset_generated _ _ hv)
      refine ⟨χ,hχ,?_⟩
      intro j hj
      by_cases hjr : j.val<r
      · change coordinatewise m ![ψ,u,v] j=φ j
        rw [coordinatewise_three_apply,hbefore j hjr,hm.1]
        exact hprefix j hjr
      · have hji : j=i := Fin.ext (by dsimp only [i]; omega)
        subst j
        change coordinatewise m ![ψ,u,v] i=φ i
        rw [coordinatewise_three_apply,huval,hvval]
        exact hm.2 (φ i) (ψ i)
  obtain ⟨ψ,hψ,hfull⟩ := hbuild n le_rfl
  have heq : ψ=φ := funext (fun j => hfull j j.isLt)
  exact heq ▸ hψ

theorem prefix_fork_sample_nonempty {n : ℕ} (hn : 0<n) (R G : Set (Fin n → D))
    (hne : R.Nonempty) (hforks : CoversPrefixForks R G) : G.Nonempty := by
  obtain ⟨φ,hφ⟩ := hne
  let i : Fin n := ⟨0,hn⟩
  have hf : PrefixFork R i (φ i) (φ i) := ⟨φ,hφ,φ,hφ,by intro _ _; rfl,rfl,rfl⟩
  obtain ⟨ψ,hψ,_⟩ := hforks i (φ i) (φ i) hf
  exact ⟨ψ,hψ⟩

theorem generated_eq_of_prefix_forks {n : ℕ} (hn : 0<n)
    (m : (Fin 3 → D) → D) (hm : IsMaltsev m) (R G : Set (Fin n → D))
    (hR : IsSubuniverse (coordinatewise m) R) (hG : G⊆R)
    (hne : R.Nonempty) (hforks : CoversPrefixForks R G) :
    generated (coordinatewise m) G=R :=
  generated_eq_of_prefix_forks_nonempty m hm R G hR hG (prefix_fork_sample_nonempty hn R G hne hforks) hforks

theorem exists_finite_prefix_fork_sample [Fintype D] (n : ℕ) (R : Set (Fin n → D)) :
    ∃ G : Finset (Fin n → D),(↑G : Set (Fin n → D))⊆R ∧
      CoversPrefixForks R (↑G : Set (Fin n → D)) ∧ G.card≤2*n*(Fintype.card D)^2 := by
  let I := Fin n × D × D
  let E := {i : I // PrefixFork R i.1 i.2.1 i.2.2}
  have hw : ∀ i : E,∃ φ∈R,∃ ψ∈R,(∀ j : Fin n,j.val < i.val.1.val → φ j=ψ j) ∧
      φ i.val.1=i.val.2.1 ∧ ψ i.val.1=i.val.2.2 := fun i => i.property
  choose left hleft right hright hbefore hleftAt hrightAt using hw
  let G : Finset (Fin n → D) := Finset.univ.image left ∪ Finset.univ.image right
  refine ⟨G,?_,?_,?_⟩
  · intro φ hφ
    rcases Finset.mem_union.mp hφ with h | h
    · obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp h
      exact hleft i
    · obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp h
      exact hright i
  · intro i a b hf
    let e : E := ⟨(i,a,b),hf⟩
    refine ⟨left e,Finset.mem_union_left _ (Finset.mem_image.mpr ⟨e,Finset.mem_univ _,rfl⟩),
      right e,Finset.mem_union_right _ (Finset.mem_image.mpr ⟨e,Finset.mem_univ _,rfl⟩),
      hbefore e,hleftAt e,hrightAt e⟩
  · have hleftCard : (Finset.univ.image left).card≤Fintype.card E := by
      simpa using Finset.card_image_le (s := Finset.univ) (f := left)
    have hrightCard : (Finset.univ.image right).card≤Fintype.card E := by
      simpa using Finset.card_image_le (s := Finset.univ) (f := right)
    calc
      G.card≤(Finset.univ.image left).card+(Finset.univ.image right).card := Finset.card_union_le _ _
      _ ≤ Fintype.card E+Fintype.card E := Nat.add_le_add hleftCard hrightCard
      _ ≤ Fintype.card I+Fintype.card I := Nat.add_le_add (Fintype.card_subtype_le _) (Fintype.card_subtype_le _)
      _ = 2*n*(Fintype.card D)^2 := by simp [I,Fintype.card_prod]; ring

theorem exists_small_maltsev_generators [Fintype D] (n : ℕ) (hn : 0<n)
    (m : (Fin 3 → D) → D) (hm : IsMaltsev m) (R : Set (Fin n → D))
    (hR : IsSubuniverse (coordinatewise m) R) (hne : R.Nonempty) :
    ∃ G : Finset (Fin n → D),(↑G : Set (Fin n → D))⊆R ∧ G.card≤2*n*(Fintype.card D)^2 ∧
      generated (coordinatewise m) (↑G : Set (Fin n → D))=R := by
  obtain ⟨G,hG,hforks,hcard⟩ := exists_finite_prefix_fork_sample n R
  exact ⟨G,hG,hcard,generated_eq_of_prefix_forks hn m hm R (↑G : Set (Fin n → D)) hR hG hne hforks⟩

end ImpDichotomy.Algebra
