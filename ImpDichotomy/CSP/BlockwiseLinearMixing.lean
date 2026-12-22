import ImpDichotomy.CSP.BlockProjectionChains
import ImpDichotomy.CSP.LinearTerminalMixing
import ImpDichotomy.CSP.ParallelogramExtension

/-!
# Unconditional blockwise linear mixing: Zhuk Lemma 8.28

The two algebras are the actual images of the relation on a finite block
and its complement. Their chains are built from predecessor subdirectness
and the two supplied partially restricted corners. No nonempty fully
restricted terminal relation is assumed. The proved 8.27 supplies an
actual relation tuple satisfying both final blocks.
-/

namespace ImpDichotomy.CSP.AlgebraicReductions

open Algebra Relations ScopedInstance

variable {I : Type} [Fintype I] [DecidableEq I] {A : I → Type} [∀ i, Fintype (A i)] {r n : ℕ}

theorem blockwise_linear_mixing
    (v : ∀ i, (Fin r → A i) → A i) (hv : ∀ i, IsSpecialWeakNearUnanimity (v i))
    (hr : 2 ≤ r) (S : StructuralDomainChain v (n + 1))
    (hlast : S.kinds (Fin.last n) = .linear)
    {R : Set (∀ i, A i)} (hR : IsSubuniverse (Relations.productOperation v) R)
    (hsub : ∀ j : Fin (n + 1), ∀ i, ∀ a ∈ S.domains j.castSucc i,
      ∃ row ∈ R, (∀ q, row q ∈ S.domains j.castSucc q) ∧ row i = a)
    (hprefix : ∃ row ∈ R, ∀ i, row i ∈ S.domains (Fin.last n).castSucc i)
    (free : Finset I) (a b : ∀ i, A i)
    (ha : ∀ i, a i ∈ S.domains (Fin.last (n + 1)) i)
    (hba : splice (free : Set I) b a ∈ R) (hab : splice (free : Set I) a b ∈ R) (hbb : b ∈ R) :
    ∃ row ∈ R, ∀ i, row i ∈ S.domains (Fin.last (n + 1)) i := by
  classical
  let f := blockProjectionHom hR free
  let g := blockProjectionHom hR freeᶜ
  letI : Fintype R := Fintype.ofFinite _
  letI : Fintype (f '' Set.univ) := Fintype.ofFinite _
  letI : Fintype (g '' Set.univ) := Fintype.ofFinite _
  have hfree : ∃ row ∈ R, ∀ i ∈ free, row i ∈ S.domains (Fin.last (n + 1)) i := by
    refine ⟨splice (free : Set I) a b, hab, ?_⟩
    intro i hi
    simpa only [splice, Finset.mem_coe, if_pos hi] using ha i
  have hcomp : ∃ row ∈ R, ∀ i ∈ freeᶜ, row i ∈ S.domains (Fin.last (n + 1)) i := by
    refine ⟨splice (free : Set I) b a, hba, ?_⟩
    intro i hi
    have hin : i ∉ free := Finset.mem_compl.mp hi
    simpa only [splice, Finset.mem_coe, if_neg hin] using ha i
  obtain ⟨T, hTstage, hTkind⟩ := exists_block_projection_chain S hv hr hR free hfree hsub
  obtain ⟨U, hUstage, hUkind⟩ := exists_block_projection_chain S hv hr hR freeᶜ hcomp hsub
  have hwR := restrictedOperation_isSpecialWeakNearUnanimity hR (productOperation_special v hv)
  have hwF := f.imageHom.specialWnu_of_surjective f.imageHom_surjective hwR
  have hwG := g.imageHom.specialWnu_of_surjective g.imageHom_surjective hwR
  let ra : R := ⟨splice (free : Set I) a b, hab⟩
  let rb : R := ⟨splice (free : Set I) b a, hba⟩
  let rc : R := ⟨b, hbb⟩
  have hgac : g.imageHom ra = g.imageHom rc := by
    apply Subtype.ext
    funext i
    have hi : i.val ∉ free := Finset.mem_compl.mp i.property
    exact if_neg hi
  have hgfbc : f.imageHom rb = f.imageHom rc := by
    apply Subtype.ext
    funext i
    exact if_pos i.property
  have hcorner : ∃ x ∈ T.stages (Fin.last (n + 1)), ∃ y ∈ U.stages (Fin.last (n + 1)),
      ∃ x' y', (x, y') ∈ homSpanRelation f.imageHom g.imageHom ∧
        (x', y) ∈ homSpanRelation f.imageHom g.imageHom ∧
        (x', y') ∈ homSpanRelation f.imageHom g.imageHom := by
    refine ⟨f.imageHom ra, ?_, g.imageHom rb, ?_, f.imageHom rc, g.imageHom rc,
      ⟨ra, rfl, hgac⟩, ⟨rb, hgfbc, rfl⟩, ⟨rc, rfl, rfl⟩⟩
    · rw [hTstage]
      intro i
      change splice (free : Set I) a b i.val ∈ S.domains (Fin.last (n + 1)) i.val
      simpa only [splice, Finset.mem_coe, if_pos i.property] using ha i.val
    · rw [hUstage]
      intro i
      have hi : i.val ∉ free := Finset.mem_compl.mp i.property
      change splice (free : Set I) b a i.val ∈ S.domains (Fin.last (n + 1)) i.val
      simpa only [splice, Finset.mem_coe, if_neg hi] using ha i.val
  have hprev : ∃ x ∈ T.stages (Fin.last n).castSucc,
      ∃ y ∈ U.stages (Fin.last n).castSucc, (x, y) ∈ homSpanRelation f.imageHom g.imageHom := by
    obtain ⟨row, hrow, hrowS⟩ := hprefix
    refine ⟨f.imageHom ⟨row, hrow⟩, ?_, g.imageHom ⟨row, hrow⟩, ?_, ⟨row, hrow⟩, rfl, rfl⟩
    · rw [hTstage]
      exact fun i => hrowS i.val
    · rw [hUstage]
      exact fun i => hrowS i.val
  obtain ⟨x, hx, y, hy, row, hfx, hgy⟩ := linear_terminal_three_corner_mixing hwF hwG hr
    (homSpanRelation_compatible f.imageHom g.imageHom)
    (homSpanRelation_subdirect _ _ f.imageHom_surjective g.imageHom_surjective)
    T U ((hTkind _).trans hlast) ((hUkind _).trans hlast) hcorner hprev
  rw [hTstage] at hx
  rw [hUstage] at hy
  refine ⟨row.val, row.property, ?_⟩
  intro i
  by_cases hi : i ∈ free
  · have heq := congrFun (congrArg Subtype.val hfx) ⟨i, hi⟩
    change row.val i = x.val ⟨i, hi⟩ at heq
    rw [heq]
    exact hx ⟨i, hi⟩
  · have hic : i ∈ freeᶜ := Finset.mem_compl.mpr hi
    have heq := congrFun (congrArg Subtype.val hgy) ⟨i, hic⟩
    change row.val i = y.val ⟨i, hic⟩ at heq
    rw [heq]
    exact hy ⟨i, hic⟩

end ImpDichotomy.CSP.AlgebraicReductions
