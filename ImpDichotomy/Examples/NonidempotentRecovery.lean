import ImpDichotomy.Examples.BooleanPartialAddition
import ImpDichotomy.Algebra.SingletonCovers
import ImpDichotomy.HardnessWitness

/-! # Appendix C.3: a minimizing recovering endomorphism need not be idempotent -/

namespace ImpDichotomy.Examples.ThreeRecovery

open scoped Classical

def rMap : Fin 3 → Fin 3 := ![0,1,0]
def aMap : Fin 3 → Fin 3 := ![0,0,1]
def zeroMap : Fin 3 → Fin 3 := fun _ => 0
def relation0 : Finset (Fin 3 → Fin 3) := {id,rMap,aMap,zeroMap}

def language : Language (Fin 3) :=
  ⟨2,fun _ => 3,![relation0,BooleanPartialAddition.ambientRelation]⟩

theorem relation0_exact : relation0={![0,0,0],![0,0,1],![0,1,0],![0,1,2]} := by decide

theorem endomorphism_iff (f : Fin 3 → Fin 3) : IsEndomorphism language f ↔ f∈relation0 := by
  revert f
  dsimp only [IsEndomorphism,language]
  decide

def rEnd : endomorphisms language := ⟨rMap,(endomorphism_iff _).mpr (by simp [relation0])⟩
def aEnd : endomorphisms language := ⟨aMap,(endomorphism_iff _).mpr (by simp [relation0])⟩
def zeroEnd : endomorphisms language := ⟨zeroMap,(endomorphism_iff _).mpr (by simp [relation0])⟩

theorem endomorphism_cases (e : endomorphisms language) : e=1 ∨ e=rEnd ∨ e=aEnd ∨ e=zeroEnd := by
  have h := (endomorphism_iff e.val).mp e.property
  simp only [relation0,Finset.mem_insert,Finset.mem_singleton] at h
  rcases h with h | h | h | h
  · exact Or.inl (Subtype.ext h)
  · exact Or.inr (Or.inl (Subtype.ext h))
  · exact Or.inr (Or.inr (Or.inl (Subtype.ext h)))
  · exact Or.inr (Or.inr (Or.inr (Subtype.ext h)))

theorem induced_not_hasTaylor (B : Finset (Fin 3)) (h0 : (0 : Fin 3)∈B) (h1 : (1 : Fin 3)∈B) :
    ¬HasTaylor (language.induced B) := by
  rintro ⟨r,hr,t,ht,hTaylor⟩
  apply BooleanPartialAddition.induced_not_hasTaylor B h0 h1
  refine ⟨r,hr,t,?_,hTaylor⟩
  intro symbol rows hrows
  exact ht (1 : Fin 2) rows hrows

theorem zero_covered : Covered language zeroEnd := covered_of_constant language zeroEnd 0 (fun _ => rfl)

theorem covered_iff_zero (e : endomorphisms language) : Covered language e ↔ e=zeroEnd := by
  constructor
  · rintro ⟨B,hB,hrange⟩
    rcases endomorphism_cases e with h | h | h | h
    · subst e
      exact False.elim (induced_not_hasTaylor B (hrange 0) (hrange 1) hB.2)
    · subst e
      exact False.elim (induced_not_hasTaylor B (hrange 0) (hrange 1) hB.2)
    · subst e
      exact False.elim (induced_not_hasTaylor B (hrange 0) (hrange 2) hB.2)
    · exact h
  · rintro rfl
    exact zero_covered

def label (a : Fin 3) : ℚ := a.val
noncomputable def query : MvPolynomial (Fin 3) ℚ := MvPolynomial.X 2
noncomputable def values (e : endomorphisms language) : ℚ := MvPolynomial.eval (label ∘ e.val) query

@[simp] theorem values_eq (e : endomorphisms language) : values e=label (e.val 2) := by simp [values,query]

@[simp] theorem one_apply (i : Fin 3) : (1 : endomorphisms language).val i=i := rfl

theorem end_eq_iff (e f : endomorphisms language) :
    e=f ↔ e.val 0=f.val 0 ∧ e.val 1=f.val 1 ∧ e.val 2=f.val 2 := by
  constructor
  · rintro rfl
    exact ⟨rfl,rfl,rfl⟩
  · rintro ⟨h0,h1,h2⟩
    apply Subtype.ext
    funext i
    fin_cases i
    · exact h0
    · exact h1
    · exact h2

theorem values_one : values 1=2 := by rw [values_eq]; rfl
theorem values_r : values rEnd=0 := by rw [values_eq]; rfl
theorem values_a : values aEnd=1 := by rw [values_eq]; rfl
theorem values_zero : values zeroEnd=0 := by rw [values_eq]; rfl

theorem query_degree : query.totalDegree≤1 := by simp [query]

theorem query_vanishes_on_covered (e : endomorphisms language) (he : Covered language e) : values e=0 := by
  rw [(covered_iff_zero e).mp he,values_eq]
  rfl

theorem values_nonzero_iff (e : endomorphisms language) : values e≠0 ↔ e=1 ∨ e=aEnd := by
  rcases endomorphism_cases e with rfl | rfl | rfl | rfl
  all_goals simp only [values_one,values_r,values_a,values_zero,end_eq_iff]
  all_goals norm_num [label,one_apply,rEnd,aEnd,zeroEnd,rMap,aMap,zeroMap,
    Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two]
  all_goals decide

theorem a_squared : aEnd*aEnd=zeroEnd := by
  apply Subtype.ext
  funext i
  fin_cases i <;> rfl

theorem a_not_idempotent : aEnd*aEnd≠aEnd := by
  rw [a_squared]
  intro h
  have hv := congrArg (fun e : endomorphisms language => e.val 2) h
  change (0 : Fin 3)=1 at hv
  exact (by decide : (0 : Fin 3)≠1) hv

theorem a_nonzero : values aEnd≠0 := by rw [values_a]; norm_num
theorem a_squared_zero : values (aEnd*aEnd)=0 := by rw [a_squared,values_zero]

theorem a_minimizes_leftIdeal (e : endomorphisms language) (he : values e≠0) :
    (principalLeftIdeal aEnd).card≤(principalLeftIdeal e).card := by
  rcases (values_nonzero_iff e).mp he with rfl | rfl
  · apply Finset.card_le_card
    simpa only [mul_one] using principalLeftIdeal_mul_subset aEnd (1 : endomorphisms language)
  · exact le_rfl

def enumerateMaps : Fin 4 → (Fin 3 → Fin 3) := ![id,rMap,aMap,zeroMap]
def enumerateEndomorphisms : Fin 4 → endomorphisms language := ![1,rEnd,aEnd,zeroEnd]

theorem enumerateMaps_injective : Function.Injective enumerateMaps := by decide

theorem enumeration_val (i : Fin 4) : (enumerateEndomorphisms i).val=enumerateMaps i := by
  fin_cases i <;> rfl

noncomputable def enumeration : Fin 4 ≃ endomorphisms language :=
  Equiv.ofBijective enumerateEndomorphisms (by
    constructor
    · intro i j h
      apply enumerateMaps_injective
      have hv := congrArg Subtype.val h
      simpa only [enumeration_val] using hv
    · intro e
      rcases endomorphism_cases e with rfl | rfl | rfl | rfl
      · exact ⟨0,rfl⟩
      · exact ⟨1,rfl⟩
      · exact ⟨2,rfl⟩
      · exact ⟨3,rfl⟩)

theorem card_endomorphisms : Fintype.card (endomorphisms language)=4 := by
  simpa using (Fintype.card_congr enumeration).symm

theorem r_mul_a : rEnd*aEnd=aEnd := by
  apply Subtype.ext
  funext i
  fin_cases i <;> rfl

theorem zero_mul_a : zeroEnd*aEnd=zeroEnd := by
  apply Subtype.ext
  funext i
  fin_cases i <;> rfl

theorem a_ne_zero : aEnd≠zeroEnd := by
  intro h
  have hv := congrArg (fun e : endomorphisms language => e.val 2) h
  change (1 : Fin 3)=0 at hv
  exact (by decide : (1 : Fin 3)≠0) hv

theorem principal_a : principalLeftIdeal aEnd={aEnd,zeroEnd} := by
  ext e
  simp only [mem_principalLeftIdeal,Finset.mem_insert,Finset.mem_singleton]
  constructor
  · rintro ⟨h,hh⟩
    rcases endomorphism_cases h with rfl | rfl | rfl | rfl
    · exact Or.inl ((one_mul aEnd).symm.trans hh).symm
    · exact Or.inl (r_mul_a.symm.trans hh).symm
    · exact Or.inr (a_squared.symm.trans hh).symm
    · exact Or.inr (zero_mul_a.symm.trans hh).symm
  · rintro (rfl | rfl)
    · exact ⟨1,one_mul aEnd⟩
    · exact ⟨zeroEnd,zero_mul_a⟩

theorem principal_a_card : (principalLeftIdeal aEnd).card=2 := by
  rw [principal_a,Finset.card_insert_of_notMem (by simpa only [Finset.mem_singleton] using a_ne_zero)]
  rfl

theorem principal_identity_card : (principalLeftIdeal (1 : endomorphisms language)).card=4 := by
  have hfull : principalLeftIdeal (1 : endomorphisms language)=Finset.univ := by
    ext e
    simp only [mem_principalLeftIdeal,Finset.mem_univ,iff_true]
    exact ⟨e,mul_one e⟩
  rw [hfull,Finset.card_univ,card_endomorphisms]

theorem a_recovers (h : endomorphisms language) (hh : values (h*aEnd)≠0) :
    ∃ k : endomorphisms language,k*h*aEnd=aEnd :=
  recover_of_minimal_principalLeftIdeal (fun e => values e≠0) aEnd a_minimizes_leftIdeal h hh

theorem substituted_query : pinRecoveryQuery aEnd.val query=MvPolynomial.X (1 : Fin 3) := by
  simp [pinRecoveryQuery,query,aEnd,aMap]

theorem substitution_nonzero_iff (h : endomorphisms language) :
    MvPolynomial.eval (label ∘ h.val) (pinRecoveryQuery aEnd.val query)≠0 ↔ h=1 ∨ h=rEnd := by
  rw [substituted_query,MvPolynomial.eval_X]
  change label (h.val 1)≠0 ↔ h=1 ∨ h=rEnd
  rcases endomorphism_cases h with rfl | rfl | rfl | rfl
  all_goals simp only [end_eq_iff]
  all_goals norm_num [one_apply,label,rEnd,aEnd,zeroEnd,rMap,aMap,zeroMap,
    Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two]
  all_goals decide

theorem exists_nonidempotent_minimizer :
    ∃ e : endomorphisms language,values e≠0 ∧ e*e≠e ∧ values (e*e)=0 ∧
      ∀ f : endomorphisms language,values f≠0 →
        (principalLeftIdeal e).card≤(principalLeftIdeal f).card :=
  ⟨aEnd,a_nonzero,a_not_idempotent,a_squared_zero,a_minimizes_leftIdeal⟩

end ImpDichotomy.Examples.ThreeRecovery
