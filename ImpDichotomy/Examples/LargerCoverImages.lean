import ImpDichotomy.Examples.LargerTaylorCover
import ImpDichotomy.PartialAdditionClosure

/-! # The thirteen maps and the seven Taylor images in Supplement D -/

namespace ImpDichotomy.Examples.LargerTaylorCover

open scoped Classical BigOperators

set_option maxRecDepth 16384
set_option maxHeartbeats 2000000

def allMaps : Finset (Fin 5 → Fin 5) :=
  {![0,0,0,0,0],![0,0,0,1,1],![0,0,0,2,2],![0,0,0,3,3],![0,0,0,4,4],
   ![0,1,2,0,1],![0,1,2,1,2],![0,1,2,2,0],![0,1,2,3,4],
   ![0,2,1,0,2],![0,2,1,1,0],![0,2,1,2,1],![0,2,1,4,3]}

theorem endomorphism_parameters (e : endomorphisms language) :
    e.val 0=0 ∧ embed (e.val 1)+embed (e.val 1)=embed (e.val 2) ∧
      embed (e.val 1)+embed (e.val 3)=embed (e.val 4) := by
  have hz : e.val 0=0 := by
    revert e
    rw [language_eq_embedding]
    exact PartialAddition.endomorphism_fixes_zero embed embed_injective 0 embed_zero
  refine ⟨hz,?_,?_⟩
  · have h := e.property (0 : Fin 1) ![1,1,2] (by decide)
    exact (relation_iff_add _).mp h
  · have h := e.property (0 : Fin 1) ![1,3,4] (by decide)
    exact (relation_iff_add _).mp h

theorem parameters_in_allMaps (u u2 v uv : Fin 5)
    (h2 : embed u+embed u=embed u2) (huv : embed u+embed v=embed uv) :
    ![0,u,u2,v,uv]∈allMaps := by
  revert u u2 v uv
  decide

theorem endomorphism_mem_allMaps (e : endomorphisms language) : e.val∈allMaps := by
  obtain ⟨h0,h2,h4⟩ := endomorphism_parameters e
  have hf : e.val = ![0,e.val 1,e.val 2,e.val 3,e.val 4] := by
    funext a
    fin_cases a
    · exact h0
    all_goals rfl
  rw [hf]
  exact parameters_in_allMaps _ _ _ _ h2 h4

theorem allMaps_preserve (f : Fin 5 → Fin 5) (hf : f∈allMaps) : IsEndomorphism language f := by
  intro symbol a ha
  fin_cases symbol
  change a∈relation at ha
  change (f ∘ a)∈relation
  simp only [allMaps,Finset.mem_insert,Finset.mem_singleton] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp only [relation,Finset.mem_insert,Finset.mem_singleton] at ha <;>
    rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl <;> decide

theorem endomorphism_iff_mem_allMaps (f : Fin 5 → Fin 5) :
    IsEndomorphism language f ↔ f∈allMaps :=
  ⟨fun h => endomorphism_mem_allMaps ⟨f,h⟩,allMaps_preserve f⟩

noncomputable def allMapsEquiv : endomorphisms language ≃ allMaps :=
  Equiv.subtypeEquivRight endomorphism_iff_mem_allMaps

theorem endomorphism_count : Fintype.card (endomorphisms language)=13 := by
  rw [Fintype.card_congr allMapsEquiv,Fintype.card_coe]
  decide

def imageOf (f : Fin 5 → Fin 5) : Finset (Fin 5) := Finset.univ.image f
def ImageAddClosed (f : Fin 5 → Fin 5) : Prop :=
  ∀ a b : Fin 5,∃ c : Fin 5,embed (f a)+embed (f b)=embed (f c)

instance imageAddClosedDecidable (f : Fin 5 → Fin 5) : Decidable (ImageAddClosed f) := by
  dsimp only [ImageAddClosed]
  infer_instance

def coveredMaps : Finset (Fin 5 → Fin 5) := allMaps.filter (fun f => ∀ a,f a∈B)
def taylorImageMaps : Finset (Fin 5 → Fin 5) := allMaps.filter ImageAddClosed
def sevenMaps : Finset (Fin 5 → Fin 5) :=
  {zero,![0,1,2,0,1],![0,1,2,1,2],![0,1,2,2,0],![0,2,1,0,2],![0,2,1,1,0],![0,2,1,2,1]}

theorem coveredMaps_card : coveredMaps.card=9 := by decide
theorem taylorImageMaps_eq : taylorImageMaps=sevenMaps := by decide
theorem taylorImageMaps_card : taylorImageMaps.card=7 := by rw [taylorImageMaps_eq]; decide

theorem mem_coveredMaps_iff (e : endomorphisms language) : e.val∈coveredMaps ↔ Covered language e := by
  rw [coveredMaps,Finset.mem_filter,covered_iff_range_in_B]
  exact ⟨And.right,fun h => ⟨endomorphism_mem_allMaps e,h⟩⟩

theorem imageTaylor_iff_add_closed (f : Fin 5 → Fin 5) (hzero : f 0=0) :
    HasTaylor (language.induced (imageOf f)) ↔ ImageAddClosed f := by
  rw [language_eq_embedding,PartialAddition.induced_embedding_eq]
  have hmem (a : Fin 5) : f a∈imageOf f := Finset.mem_image.mpr ⟨a,Finset.mem_univ _,rfl⟩
  have h0 : (0 : Group)∈PartialAddition.image (fun a : imageOf f => embed a.val) :=
    (PartialAddition.mem_image _ _).mpr ⟨⟨f 0,hmem 0⟩,by change embed (f 0)=0; rw [hzero,embed_zero]⟩
  rw [PartialAddition.hasTaylor_embedding_iff_add_closed (fun a : imageOf f => embed a.val)
    (fun _ _ h => Subtype.ext (embed_injective h)) h0]
  constructor
  · intro h a b
    obtain ⟨c,hc⟩ := h ⟨f a,hmem a⟩ ⟨f b,hmem b⟩
    obtain ⟨d,_,hd⟩ := Finset.mem_image.mp c.property
    exact ⟨d,by simpa only [hd] using hc⟩
  · intro h a b
    obtain ⟨x,_,hx⟩ := Finset.mem_image.mp a.property
    obtain ⟨y,_,hy⟩ := Finset.mem_image.mp b.property
    obtain ⟨z,hz⟩ := h x y
    exact ⟨⟨f z,hmem z⟩,by simpa only [hx,hy] using hz⟩

theorem mem_taylorImageMaps_iff (e : endomorphisms language) :
    e.val∈taylorImageMaps ↔ HasTaylor (language.induced (imageOf e.val)) := by
  rw [imageTaylor_iff_add_closed e.val (endomorphism_parameters e).1]
  rw [taylorImageMaps,Finset.mem_filter]
  exact ⟨And.right,fun h => ⟨endomorphism_mem_allMaps e,h⟩⟩

noncomputable def coveredMapsEquiv : CoveredEndomorphism language ≃ coveredMaps where
  toFun e := ⟨e.val.val,(mem_coveredMaps_iff e.val).mpr e.property⟩
  invFun f :=
    let e : endomorphisms language := ⟨f.val,allMaps_preserve f.val (Finset.mem_filter.mp f.property).1⟩
    ⟨e,(mem_coveredMaps_iff e).mp f.property⟩
  left_inv _ := rfl
  right_inv _ := rfl

theorem covered_endomorphism_count : Fintype.card (CoveredEndomorphism language)=9 := by
  rw [Fintype.card_congr coveredMapsEquiv,Fintype.card_coe,coveredMaps_card]

abbrev ImageTaylorEndomorphism :=
  {e : endomorphisms language // HasTaylor (language.induced (imageOf e.val))}

noncomputable instance : Fintype ImageTaylorEndomorphism := Fintype.ofFinite _

noncomputable def taylorImageMapsEquiv : ImageTaylorEndomorphism ≃ taylorImageMaps where
  toFun e := ⟨e.val.val,(mem_taylorImageMaps_iff e.val).mpr e.property⟩
  invFun f :=
    let e : endomorphisms language := ⟨f.val,allMaps_preserve f.val (Finset.mem_filter.mp f.property).1⟩
    ⟨e,(mem_taylorImageMaps_iff e).mp f.property⟩
  left_inv _ := rfl
  right_inv _ := rfl

theorem taylor_image_endomorphism_count : Fintype.card ImageTaylorEndomorphism=7 := by
  rw [Fintype.card_congr taylorImageMapsEquiv,Fintype.card_coe,taylorImageMaps_card]

noncomputable def imageObstruction : MvPolynomial (Fin 5) ℚ :=
  MvPolynomial.X 3*MvPolynomial.X 3+MvPolynomial.X 4*MvPolynomial.X 4+
    MvPolynomial.X 3*MvPolynomial.X 4-MvPolynomial.C 3*MvPolynomial.X 3-
      MvPolynomial.C 3*MvPolynomial.X 4+MvPolynomial.X 1*MvPolynomial.X 2

theorem imageObstruction_degree : imageObstruction.totalDegree≤2 := by
  have hm (i j : Fin 5) : (MvPolynomial.X i*MvPolynomial.X j : MvPolynomial (Fin 5) ℚ).totalDegree≤2 :=
    (MvPolynomial.totalDegree_mul _ _).trans (by simp)
  have hs (i : Fin 5) : (MvPolynomial.C 3*MvPolynomial.X i : MvPolynomial (Fin 5) ℚ).totalDegree≤2 :=
    (MvPolynomial.totalDegree_mul _ _).trans (by simp)
  exact (MvPolynomial.totalDegree_add _ _).trans (max_le
    ((MvPolynomial.totalDegree_sub _ _).trans (max_le
      ((MvPolynomial.totalDegree_sub _ _).trans (max_le
        ((MvPolynomial.totalDegree_add _ _).trans (max_le
          ((MvPolynomial.totalDegree_add _ _).trans (max_le (hm 3 3) (hm 4 4))) (hm 3 4)))
        (hs 3))) (hs 4))) (hm 1 2))

theorem imageObstruction_eval (f : Fin 5 → Fin 5) :
    MvPolynomial.eval (label ∘ f) imageObstruction =
      label (f 3)*label (f 3)+label (f 4)*label (f 4)+label (f 3)*label (f 4)-
        3*label (f 3)-3*label (f 4)+label (f 1)*label (f 2) := by
  simp [imageObstruction,Function.comp_def]

theorem imageObstruction_good_zero (f : Fin 5 → Fin 5) (hf : f∈sevenMaps) :
    MvPolynomial.eval (label ∘ f) imageObstruction=0 := by
  rw [imageObstruction_eval]
  simp only [sevenMaps,Finset.mem_insert,Finset.mem_singleton] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    norm_num [label,zero,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,
      Matrix.cons_val_three,Matrix.cons_val_four]

theorem imageObstruction_identity : MvPolynomial.eval label imageObstruction=18 := by
  simpa only [Function.comp_id] using imageObstruction_eval id |>.trans (by norm_num [label])

noncomputable def imageTaylorSpace : Submodule ℚ (BoundedMonomial (Fin 5) 2 → ℚ) :=
  Submodule.span ℚ {v | ∃ e : endomorphisms language,
    HasTaylor (language.induced (imageOf e.val)) ∧ evaluationVector 2 label e.val=v}

theorem not_mem_imageTaylorSpace : evaluationVector 2 label id∉imageTaylorSpace := by
  let E := {e : endomorphisms language // HasTaylor (language.induced (imageOf e.val))}
  letI : Fintype E := Fintype.ofFinite _
  have hset : {v | ∃ e : endomorphisms language,
      HasTaylor (language.induced (imageOf e.val)) ∧ evaluationVector 2 label e.val=v}=
      Set.range (fun e : E => evaluationVector 2 label e.val.val) := by
    ext v
    constructor
    · rintro ⟨e,he,rfl⟩
      exact ⟨⟨e,he⟩,rfl⟩
    · rintro ⟨e,rfl⟩
      exact ⟨e.val,e.property,rfl⟩
  intro hspan
  change evaluationVector 2 label id∈Submodule.span ℚ _ at hspan
  rw [hset] at hspan
  obtain ⟨w,hw⟩ := (Submodule.mem_span_range_iff_exists_fun ℚ).mp hspan
  have hi := weighted_evaluation_vectors_give_canonical_identity 2 label (fun e : E => e.val.val) w hw.symm
  have h := hi imageObstruction imageObstruction_degree
  have hz : (∑ e : E,w e*MvPolynomial.eval (label ∘ e.val.val) imageObstruction)=0 := by
    apply Finset.sum_eq_zero
    intro e _
    have he : e.val.val∈sevenMaps := by
      rw [← taylorImageMaps_eq]
      exact (mem_taylorImageMaps_iff e.val).mpr e.property
    rw [imageObstruction_good_zero e.val.val he,mul_zero]
  rw [imageObstruction_identity,hz] at h
  norm_num at h

theorem restricting_to_taylor_images_loses_reconstruction :
    SpanCondition language 2 label ∧ evaluationVector 2 label id∉imageTaylorSpace :=
  ⟨spanCondition_two,not_mem_imageTaylorSpace⟩

theorem cubic_allMaps_noninjective_zero (f : Fin 5 → Fin 5) (hf : f∈allMaps)
    (h : ¬Function.Injective f) : MvPolynomial.eval (label ∘ f) cubic=0 := by
  rw [cubic_eval]
  simp only [allMaps,Finset.mem_insert,Finset.mem_singleton] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first
    | exact False.elim (h (by decide))
    | norm_num [label,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,
        Matrix.cons_val_three,Matrix.cons_val_four]

theorem cubic_noninjective_zero (e : endomorphisms language) (h : ¬Function.Injective e.val) :
    MvPolynomial.eval (label ∘ e.val) cubic=0 :=
  cubic_allMaps_noninjective_zero e.val (endomorphism_mem_allMaps e) h

theorem beta_image_not_hasTaylor : ¬HasTaylor (language.induced (imageOf beta)) := by
  intro ht
  obtain ⟨c,hc⟩ := (imageTaylor_iff_add_closed beta rfl).mp ht 3 3
  have hbad : ∀ c : Fin 5,embed (beta 3)+embed (beta 3)≠embed (beta c) := by decide
  exact hbad c hc

theorem twiceBeta_image_not_hasTaylor : ¬HasTaylor (language.induced (imageOf twiceBeta)) := by
  intro ht
  obtain ⟨c,hc⟩ := (imageTaylor_iff_add_closed twiceBeta rfl).mp ht 3 3
  have hbad : ∀ c : Fin 5,embed (twiceBeta 3)+embed (twiceBeta 3)≠embed (twiceBeta c) := by decide
  exact hbad c hc

theorem larger_cover_is_necessary_for_these_maps :
    Covered language (endomorphism 1) ∧ Covered language (endomorphism 2) ∧
      ¬HasTaylor (language.induced (imageOf beta)) ∧
      ¬HasTaylor (language.induced (imageOf twiceBeta)) :=
  ⟨maps_covered 1,maps_covered 2,beta_image_not_hasTaylor,twiceBeta_image_not_hasTaylor⟩

end ImpDichotomy.Examples.LargerTaylorCover
