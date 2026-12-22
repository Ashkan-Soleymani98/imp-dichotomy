import ImpDichotomy.CSP.MinimalPCClasses
import ImpDichotomy.CSP.NextPrioritizedNonlinearOrLinear

/-!
# Fixed finite catalogues of actual proper nonlinear domain choices

The ambient carrier and operation are fixed program data. Each entry is
chosen among literal subsets of that carrier, minimizing cardinality.
The proofs below concern those actual subsets and their restricted
algebras; no varying algebraic decision is assigned unit cost.
-/

namespace ImpDichotomy.Complexity.NonlinearDomainCatalogue

open Algebra CSP.AlgebraicReductions

variable {D : Type} [Fintype D] [DecidableEq D] {r : ℕ}

abbrev Kind := Fin 3

def relative (S B : Finset D) : Set (S : Set D) := {a | a.val∈B}

def Property (kind : Kind) {S : Finset D} (w : (Fin r→D)→D)
    (hS : IsSubuniverse w (S : Set D)) (B : Finset D) : Prop :=
  if kind=0 then BinaryAbsorbs (restrictedOperation hS) Set.univ (relative S B)
  else if kind=1 then IsCenter (restrictedOperation hS) (relative S B)
  else IsPCSubuniverse (restrictedOperation hS) (relative S B)

def Candidate (w : (Fin r→D)→D) (kind : Kind) (S B : Finset D) : Prop :=
  B.Nonempty ∧ B⊂S ∧ ∃hS : IsSubuniverse w (S : Set D),Property kind w hS B

noncomputable def selected (w : (Fin r→D)→D) (kind : Kind) (S : Finset D)
    (h : ∃B,Candidate w kind S B) : Finset D :=
  Classical.choose (Set.exists_min_image {B | Candidate w kind S B} Finset.card
    (Set.toFinite _) h)

theorem selected_spec (w : (Fin r→D)→D) (kind : Kind) (S : Finset D)
    (h : ∃B,Candidate w kind S B) :
    Candidate w kind S (selected w kind S h) ∧
      ∀ B,Candidate w kind S B → (selected w kind S h).card≤B.card :=
  Classical.choose_spec (Set.exists_min_image {B | Candidate w kind S B} Finset.card
    (Set.toFinite _) h)

noncomputable def choice (w : (Fin r→D)→D) (kind : Kind) (S : Finset D) : Bool×Finset D := by
  classical
  exact if h : ∃B,Candidate w kind S B then (true,selected w kind S h) else (false,∅)

theorem choice_flag_iff (w : (Fin r→D)→D) (kind : Kind) (S : Finset D) :
    (choice w kind S).1=true ↔ ∃B,Candidate w kind S B := by
  classical
  unfold choice
  split_ifs <;> simp_all

theorem choice_spec (w : (Fin r→D)→D) (kind : Kind) (S : Finset D)
    (h : (choice w kind S).1=true) :
    Candidate w kind S (choice w kind S).2 ∧
      ∀ B,Candidate w kind S B → ((choice w kind S).2).card≤B.card := by
  classical
  have hex : ∃B,Candidate w kind S B := (choice_flag_iff w kind S).mp h
  rw [choice,dif_pos hex]
  exact selected_spec w kind S hex

theorem choice_empty (w : (Fin r→D)→D) (kind : Kind) : choice w kind (∅ : Finset D)=(false,∅) := by
  classical
  have hn : ¬∃ B,Candidate w kind ∅ B := by
    rintro ⟨B,hne,hsub,_⟩
    obtain ⟨a,ha⟩ := hne
    exact Finset.not_mem_empty a (hsub.subset ha)
  simp only [choice,dif_neg hn]

noncomputable def imageSubset (S : Finset D) (C : Set (S : Set D)) : Finset D :=
  (Subtype.val '' C).toFinite.toFinset

theorem mem_imageSubset (S : Finset D) (C : Set (S : Set D)) (a : D) :
    a∈imageSubset S C ↔ ∃b∈C,b.val=a := Set.Finite.mem_toFinset _

theorem imageSubset_subset (S : Finset D) (C : Set (S : Set D)) : imageSubset S C⊆S := by
  intro a ha
  obtain ⟨b,_,rfl⟩ := (mem_imageSubset S C a).mp ha
  exact b.property

theorem relative_imageSubset (S : Finset D) (C : Set (S : Set D)) :
    relative S (imageSubset S C)=C := by
  ext a
  exact ⟨fun h => by
    obtain ⟨b,hb,hba⟩ := (mem_imageSubset S C a.val).mp h
    exact (Subtype.ext hba : b=a) ▸ hb,
    fun h => (mem_imageSubset S C a.val).mpr ⟨a,h,rfl⟩⟩

theorem relative_eq_univ_iff (S B : Finset D) (hBS : B⊆S) :
    relative S B=Set.univ ↔ B=S := by
  constructor
  · intro h
    apply Finset.Subset.antisymm hBS
    intro a ha
    have hh : (⟨a,ha⟩ : (S : Set D))∈relative S B := by rw [h]; exact Set.mem_univ _
    exact hh
  · rintro rfl
    exact Set.eq_univ_of_forall (fun a => a.property)

theorem candidate_imageSubset (w : (Fin r→D)→D) (kind : Kind) {S : Finset D}
    (hS : IsSubuniverse w (S : Set D)) (C : Set (S : Set D))
    (hne : C.Nonempty) (hproper : C≠Set.univ)
    (hC : Property kind w hS (imageSubset S C)) : Candidate w kind S (imageSubset S C) := by
  refine ⟨?_,Finset.ssubset_iff_subset_ne.mpr ⟨imageSubset_subset S C,?_⟩,hS,hC⟩
  · obtain ⟨a,ha⟩ := hne
    exact ⟨a.val,(mem_imageSubset S C a.val).mpr ⟨a,ha,rfl⟩⟩
  · intro heq
    apply hproper
    rw [←relative_imageSubset S C,heq]
    exact (relative_eq_univ_iff S S (Finset.Subset.refl S)).mpr rfl

theorem choice_absorbing_false_iff (w : (Fin r→D)→D) {S : Finset D}
    (hS : IsSubuniverse w (S : Set D)) :
    (choice w 0 S).1=false ↔ NoProperBinaryAbsorber (restrictedOperation hS) := by
  classical
  constructor
  · intro hf C hne hC
    by_contra hp
    have hc : Candidate w 0 S (imageSubset S C) := candidate_imageSubset w 0 hS C hne hp (by
      simpa only [Property,if_pos rfl,relative_imageSubset] using hC)
    have ht := (choice_flag_iff w 0 S).mpr ⟨_,hc⟩
    simp only [hf,Bool.false_eq_true] at ht
  · intro hn
    cases hf : (choice w 0 S).1
    · rfl
    · obtain ⟨B,hB,hsub,hclosed,hproperty⟩ := (choice_flag_iff w 0 S).mp hf
      have hC : BinaryAbsorbs (restrictedOperation hS) Set.univ (relative S B) := by
        simpa only [Property,if_pos rfl] using hproperty
      have hne : (relative S B).Nonempty := by
        obtain ⟨a,ha⟩ := hB
        exact ⟨⟨a,hsub.subset ha⟩,ha⟩
      have he := (relative_eq_univ_iff S B hsub.subset).mp (hn _ hne hC)
      exact (hsub.ne he).elim

theorem choice_center_false_iff (w : (Fin r→D)→D) {S : Finset D}
    (hS : IsSubuniverse w (S : Set D)) :
    (choice w 1 S).1=false ↔ NoProperCenter (restrictedOperation hS) := by
  classical
  constructor
  · intro hf C hne hC
    by_contra hp
    have hc : Candidate w 1 S (imageSubset S C) := candidate_imageSubset w 1 hS C hne hp (by
      simpa only [Property,show (1 : Kind)≠0 by decide,if_false,if_pos rfl,relative_imageSubset] using hC)
    have ht := (choice_flag_iff w 1 S).mpr ⟨_,hc⟩
    simp only [hf,Bool.false_eq_true] at ht
  · intro hn
    cases hf : (choice w 1 S).1
    · rfl
    · obtain ⟨B,hB,hsub,hclosed,hproperty⟩ := (choice_flag_iff w 1 S).mp hf
      have hC : IsCenter (restrictedOperation hS) (relative S B) := by
        simpa only [Property,show (1 : Kind)≠0 by decide,if_false,if_pos rfl] using hproperty
      have hne : (relative S B).Nonempty := by
        obtain ⟨a,ha⟩ := hB
        exact ⟨⟨a,hsub.subset ha⟩,ha⟩
      have he := (relative_eq_univ_iff S B hsub.subset).mp (hn _ hne hC)
      exact (hsub.ne he).elim

end ImpDichotomy.Complexity.NonlinearDomainCatalogue
