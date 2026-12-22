import ImpDichotomy.PartialAddition

/-! # Partial addition is Taylor exactly on subgroups (Supplement C.1) -/

namespace ImpDichotomy.PartialAddition

open Algebra Reconstruction
open scoped Classical BigOperators

variable {H : Type} [AddCommGroup H] [Fintype H]

theorem cyclic_add_closed (A : Finset H) (h0 : (0 : H)∈A) {n : ℕ}
    (t : (Fin (n+2) → A) → A) (ht : Preserves (language A) t) (hid : IsIdempotent t)
    (hc : IsFinCyclic t) : ∀ a b : A,a.val+b.val∈A := by
  let g : A → A := fun a => t (spike A h0 0 a)
  have hscale (a : A) : (n+2) • (g a).val=a.val := by
    have h := cyclic_sum_decomposition A h0 t ht hid hc (fun _ => a)
    rw [hid] at h
    simpa only [g,Finset.sum_const,Finset.card_univ,Fintype.card_fin] using h.symm
  have hginj : Function.Injective g := by
    intro a b hab
    apply Subtype.ext
    rw [← hscale a,← hscale b,hab]
  have hgsurj := Finite.surjective_of_injective hginj
  have hpair (a b : A) : (g a).val+(g b).val∈A := by
    let j : Fin (n+2) := ⟨1,by omega⟩
    have hj : j≠0 := by
      intro h
      have hv := congrArg Fin.val h
      change 1=0 at hv
      omega
    let c : Fin (n+2) → A := fun i => if i=0 then a else if i=j then b else ⟨0,h0⟩
    have hsum : ∀ i,(spike A h0 0 a i).val+(spike A h0 j b i).val=(c i).val := by
      intro i
      by_cases hi : i=0
      · subst i
        simp [spike,c,hj.symm]
      · by_cases hij : i=j <;> simp [spike,c,hi,hij,hj]
    have hadd := preserves_addition t ht (spike A h0 0 a) (spike A h0 j b) c hsum
    rw [cyclic_spike_constant A h0 t hc b j] at hadd
    change (g a).val+(g b).val=(t c).val at hadd
    rw [hadd]
    exact (t c).property
  intro a b
  obtain ⟨x,hx⟩ := hgsurj a
  obtain ⟨y,hy⟩ := hgsurj b
  rw [← hx,← hy]
  exact hpair x y

theorem add_closed_of_hasTaylor (A : Finset H) (h0 : (0 : H)∈A) (hTaylor : HasTaylor (language A)) :
    ∀ a b : A,a.val+b.val∈A := by
  obtain ⟨p,hpbound,hp⟩ := Nat.exists_infinite_primes (Fintype.card A+2)
  obtain ⟨t,ht,hid,hc⟩ := hasTaylor_exists_prime_cyclic_polymorphism (language A) hTaylor hp (by omega)
  obtain ⟨n,hn⟩ : ∃ n,p=n+2 := ⟨p-2,by have htwo := hp.two_le; omega⟩
  subst p
  exact cyclic_add_closed A h0 t ht hid hc

theorem neg_closed_of_add_closed (A : Finset H) (h0 : (0 : H)∈A)
    (hadd : ∀ a b : A,a.val+b.val∈A) (a : A) : -a.val∈A := by
  let shift : A → A := fun b => ⟨b.val+a.val,hadd b a⟩
  have hinj : Function.Injective shift := by
    intro b c h
    apply Subtype.ext
    exact add_right_cancel (congrArg Subtype.val h)
  obtain ⟨b,hb⟩ := (Finite.surjective_of_injective hinj) ⟨0,h0⟩
  have heq : b.val+a.val=0 := congrArg Subtype.val hb
  have hneg : b.val= -a.val := eq_neg_of_add_eq_zero_left heq
  rw [← hneg]
  exact b.property

def subgroupOfAddClosed (A : Finset H) (h0 : (0 : H)∈A)
    (hadd : ∀ a b : A,a.val+b.val∈A) : AddSubgroup H where
  carrier := (↑A : Set H)
  zero_mem' := h0
  add_mem' ha hb := hadd ⟨_,ha⟩ ⟨_,hb⟩
  neg_mem' ha := neg_closed_of_add_closed A h0 hadd ⟨_,ha⟩

def heap (A : Finset H) (hadd : ∀ a b : A,a.val+b.val∈A)
    (hneg : ∀ a : A,-a.val∈A) (a : Fin 3 → A) : A :=
  ⟨(a 0).val-(a 1).val+(a 2).val,
    by simpa only [sub_eq_add_neg] using
      hadd ⟨(a 0).val+(-(a 1).val),hadd (a 0) ⟨_,hneg (a 1)⟩⟩ (a 2)⟩

theorem heap_isTaylor (A : Finset H) (hadd : ∀ a b : A,a.val+b.val∈A)
    (hneg : ∀ a : A,-a.val∈A) : IsTaylor (heap A hadd hneg) := by
  refine ⟨?_,?_⟩
  · intro a
    apply Subtype.ext
    simp [heap]
  · intro i
    fin_cases i
    · refine ⟨![false,true,true],![true,true,false],rfl,rfl,?_⟩
      intro x y
      apply Subtype.ext
      simp [heap]
    · refine ⟨![true,false,false],![true,true,true],rfl,rfl,?_⟩
      intro x y
      apply Subtype.ext
      simp [heap]
    · refine ⟨![true,true,false],![false,true,true],rfl,rfl,?_⟩
      intro x y
      apply Subtype.ext
      simp [heap]

theorem heap_preserves (A : Finset H) (hadd : ∀ a b : A,a.val+b.val∈A)
    (hneg : ∀ a : A,-a.val∈A) : Preserves (language A) (heap A hadd hneg) := by
  intro symbol rows hrows
  let R : Fin 3 → Fin 3 → A := rows
  have h (j : Fin 3) : (R j 0).val+(R j 1).val=(R j 2).val :=
    (mem_table A _).mp (hrows j)
  apply (mem_table A _).mpr
  change ((R 0 0).val-(R 1 0).val+(R 2 0).val)+
    ((R 0 1).val-(R 1 1).val+(R 2 1).val) =
    (R 0 2).val-(R 1 2).val+(R 2 2).val
  rw [← h 0,← h 1,← h 2]
  abel

theorem hasTaylor_of_add_closed (A : Finset H) (h0 : (0 : H)∈A)
    (hadd : ∀ a b : A,a.val+b.val∈A) : HasTaylor (language A) := by
  let hneg := neg_closed_of_add_closed A h0 hadd
  exact ⟨3,by decide,heap A hadd hneg,heap_preserves A hadd hneg,heap_isTaylor A hadd hneg⟩

theorem hasTaylor_iff_subgroup (A : Finset H) (h0 : (0 : H)∈A) :
    HasTaylor (language A) ↔ ∃ G : AddSubgroup H, (↑A : Set H)=(G : Set H) := by
  constructor
  · intro hTaylor
    exact ⟨subgroupOfAddClosed A h0 (add_closed_of_hasTaylor A h0 hTaylor),rfl⟩
  · rintro ⟨G,hG⟩
    apply hasTaylor_of_add_closed A h0
    intro a b
    have ha : a.val∈(G : Set H) := by rw [← hG]; exact a.property
    have hb : b.val∈(G : Set H) := by rw [← hG]; exact b.property
    have hmem := G.add_mem ha hb
    change a.val+b.val∈(G : Set H) at hmem
    rwa [← hG] at hmem

end ImpDichotomy.PartialAddition
