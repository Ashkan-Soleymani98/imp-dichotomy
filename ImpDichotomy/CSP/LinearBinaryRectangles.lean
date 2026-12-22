import ImpDichotomy.CSP.LinearBinaryFibers
import ImpDichotomy.CSP.BinaryCongruenceTransport

/-!
# Rectangular binary relations with a linear factor

Finite cliques in the actual right fork have a common left neighbor.
The proved equal-fiber theorem then fills every fourth corner. This is
the argument of source 7.24, with the fork and every neighbor constructed
from the original relation.
-/

namespace ImpDichotomy.CSP.AlgebraicReductions

open Algebra Relations

variable {D E : Type} {r : ℕ} {w : (Fin r → D) → D} {v : (Fin r → E) → E}

theorem linear_binaryRightFork_trans (hr : 2 ≤ r) (hv : IsLinear v)
    {R : Set (D × E)} (hR : CompatibleRelation w v R) :
    Transitive (fun b c => (b,c) ∈ binaryRightFork R) := by
  classical
  rintro a b c ⟨x,hxa,hxb⟩ ⟨y,hyb,hyc⟩
  let p : Fin r := ⟨0,by omega⟩
  let q : Fin r := ⟨1,by omega⟩
  have hpq : p ≠ q := by intro h; have := congrArg Fin.val h; simp only [p,q] at this; omega
  let args := oneException x y q
  have hfirst : (w args, pointed v p b a) ∈ R := by
    apply hR args (oneException b a p)
    intro j
    by_cases hjq : j=q
    · subst j
      simpa only [args,oneException,if_pos rfl,if_neg (Ne.symm hpq)] using hyb
    · by_cases hjp : j=p
      · subst j
        simpa only [args,oneException,if_neg hpq,if_pos rfl] using hxa
      · simpa only [args,oneException,if_neg hjq,if_neg hjp] using hxb
  have hlast : (w args, pointed v q b c) ∈ R := by
    apply hR args (oneException b c q)
    intro j
    by_cases hjq : j=q
    · subst j
      simpa only [args,oneException,if_pos rfl] using hyc
    · simpa only [args,oneException,if_neg hjq] using hxb
  exact ⟨w args, by simpa only [hv.pointed_eq] using hfirst,
    by simpa only [hv.pointed_eq] using hlast⟩

theorem linear_fork_clique_common_neighbor (hr : 2 ≤ r) (hv : IsLinear v)
    {R : Set (D × E)} (hR : CompatibleRelation w v R) (S : Finset E)
    (hne : S.Nonempty)
    (hclique : ∀ b ∈ S, ∀ c ∈ S, (b,c) ∈ binaryRightFork R) :
    ∃ a : D, ∀ b ∈ S, (a,b) ∈ R := by
  classical
  revert hne hclique
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    intro hne hclique
    by_cases hsmall : S.card ≤ 2
    · by_cases hone : S.card = 1
      · obtain ⟨b,rfl⟩ := Finset.card_eq_one.mp hone
        obtain ⟨a,ha,_⟩ := hclique b (by simp) b (by simp)
        exact ⟨a,by simpa only [Finset.mem_singleton,forall_eq] using ha⟩
      · have htwo : S.card=2 := by have := Finset.card_pos.mpr hne; omega
        obtain ⟨b,c,_,rfl⟩ := Finset.card_eq_two.mp htwo
        obtain ⟨a,hb,hc⟩ := hclique b (by simp) c (by simp)
        exact ⟨a,by simp only [Finset.mem_insert,Finset.mem_singleton,forall_eq_or_imp,forall_eq]; exact ⟨hb,hc⟩⟩
    · have hbig : 2 < S.card := by omega
      obtain ⟨b,c,z,hb,hc,hz,hbc,hbz,hcz⟩ := Finset.two_lt_card_iff.mp hbig
      have hz1 : z ∈ S.erase b := Finset.mem_erase.mpr ⟨Ne.symm hbz,hz⟩
      have hz2 : z ∈ S.erase c := Finset.mem_erase.mpr ⟨Ne.symm hcz,hz⟩
      have hz3 : z ∈ (S.erase b).erase c := Finset.mem_erase.mpr ⟨Ne.symm hcz,hz1⟩
      have hclique' (T : Finset E) (hT : T ⊆ S) :
          ∀ u ∈ T, ∀ v ∈ T, (u,v) ∈ binaryRightFork R :=
        fun u hu v hv => hclique u (hT hu) v (hT hv)
      obtain ⟨a₁,ha₁⟩ := ih (S.erase b) (Finset.erase_ssubset hb) ⟨z,hz1⟩
        (hclique' _ (Finset.erase_subset b S))
      obtain ⟨a₂,ha₂⟩ := ih (S.erase c) (Finset.erase_ssubset hc) ⟨z,hz2⟩
        (hclique' _ (Finset.erase_subset c S))
      obtain ⟨a₃,ha₃⟩ := ih ((S.erase b).erase c)
        (ssubset_of_subset_of_ssubset (Finset.erase_subset c (S.erase b)) (Finset.erase_ssubset hb))
        ⟨z,hz3⟩ (hclique' _ ((Finset.erase_subset c (S.erase b)).trans (Finset.erase_subset b S)))
      let p : Fin r := ⟨0,by omega⟩
      let q : Fin r := ⟨1,by omega⟩
      have hpq : p ≠ q := by intro h; have := congrArg Fin.val h; simp only [p,q] at this; omega
      let args : Fin r → D := fun j => if j=p then a₁ else if j=q then a₂ else a₃
      refine ⟨w args,?_⟩
      intro y hy
      by_cases hyb : y=b
      · subst y
        have hrow : (w args,pointed v q z b) ∈ R := by
          apply hR args (oneException z b q)
          intro j
          by_cases hjp : j=p
          · subst j
            simpa only [args,oneException,if_pos rfl,if_neg hpq] using ha₁ z hz1
          · by_cases hjq : j=q
            · subst j
              simpa only [args,oneException,if_neg (Ne.symm hpq),if_pos rfl] using
                ha₂ b (Finset.mem_erase.mpr ⟨hbc,hb⟩)
            · simpa only [args,oneException,if_neg hjp,if_neg hjq] using ha₃ z hz3
        simpa only [hv.pointed_eq] using hrow
      · by_cases hyc : y=c
        · subst y
          have hrow : (w args,pointed v p z c) ∈ R := by
            apply hR args (oneException z c p)
            intro j
            by_cases hjp : j=p
            · subst j
              simpa only [args,oneException,if_pos rfl] using
                ha₁ c (Finset.mem_erase.mpr ⟨Ne.symm hbc,hc⟩)
            · by_cases hjq : j=q
              · subst j
                simpa only [args,oneException,if_neg (Ne.symm hpq),if_pos rfl] using ha₂ z hz2
              · simpa only [args,oneException,if_neg hjp,if_neg hjq] using ha₃ z hz3
          simpa only [hv.pointed_eq] using hrow
        · have hrow : (w args,v (fun _ => y)) ∈ R := by
            apply hR args (fun _ => y)
            intro j
            dsimp only [args]
            split
            · exact ha₁ y (Finset.mem_erase.mpr ⟨hyb,hy⟩)
            · split
              · exact ha₂ y (Finset.mem_erase.mpr ⟨hyc,hy⟩)
              · exact ha₃ y (Finset.mem_erase.mpr ⟨hyc,Finset.mem_erase.mpr ⟨hyb,hy⟩⟩)
          simpa only [hv.1 y] using hrow

theorem linear_binary_pairRectangular [Fintype D] [Fintype E]
    (hr : 2 ≤ r) (hv : IsLinear v) (hno : NoProperBinaryAbsorber w)
    {R : Set (D × E)} (hR : CompatibleRelation w v R)
    (hleft : ∀ a : D, ∃ b : E, (a,b) ∈ R) : PairRectangular R := by
  classical
  intro a a' b b' hab ha'b ha'b'
  let S : Finset E := Finset.univ.filter (fun z => (b,z) ∈ binaryRightFork R)
  have hmem (z : E) : z ∈ S ↔ (b,z) ∈ binaryRightFork R := by simp [S]
  have hb : b ∈ S := (hmem b).mpr ⟨a,hab,hab⟩
  have hclique : ∀ u ∈ S, ∀ z ∈ S, (u,z) ∈ binaryRightFork R := by
    intro u hu z hz
    obtain ⟨x,hxb,hxu⟩ := (hmem u).mp hu
    exact linear_binaryRightFork_trans hr hv hR ⟨x,hxu,hxb⟩ ((hmem z).mp hz)
  obtain ⟨c,hc⟩ := linear_fork_clique_common_neighbor hr hv hR S ⟨b,hb⟩ hclique
  have hsubset : binaryFiber R a ⊆ binaryFiber R c := by
    intro z hz
    apply (mem_binaryFiber R _ _).mpr
    exact hc z ((hmem z).mpr ⟨a,hab,(mem_binaryFiber R _ _).mp hz⟩)
  have heq : binaryFiber R a = binaryFiber R c :=
    Finset.eq_of_subset_of_card_le hsubset (binaryFiber_card_eq hr hv hno hR hleft c a).le
  apply (mem_binaryFiber R _ _).mp
  rw [heq]
  exact (mem_binaryFiber R _ _).mpr (hc b' ((hmem b').mpr ⟨a',ha'b,ha'b'⟩))

end ImpDichotomy.CSP.AlgebraicReductions
