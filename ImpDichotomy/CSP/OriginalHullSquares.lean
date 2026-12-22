import ImpDichotomy.CSP.ThreeCornerCorePaths

/-!
# Square completion in the actual original filled hull

This proves the unique-completion specialization of
arXiv:1501.04597v2, Lemma 9.9. Three original repairs give an actual
operation row. If the corresponding missing-corner repair were excluded,
keyness maps it to the retained core key. Its literal three-repair target
path supplies pointed readback in the actual affine ternary section.
The mapped actual row would then equal the excluded core key, a
contradiction. Original reduced-domain preservation is never attributed
to the minimum retraction.
-/

namespace ImpDichotomy.CSP.Relations.CoordinateBlocks

open Algebra KeyRetracts

private theorem three_distinct_injective {I : Type} (i j l : I)
    (hij : i≠j) (hil : i≠l) (hjl : j≠l) :
    Function.Injective (![i,j,l] : Fin 3 → I) := by
  intro r s hrs
  fin_cases r <;> fin_cases s <;> simp_all

private theorem missing_corner_repair
    {n k : ℕ} {A : Fin n → Type} [∀ i,Finite (A i)]
    {R : Set (∀ i,A i)} {α : ∀ i,A i} (C : VectorRetraction R α)
    (w : ∀ i,(Fin k → A i) → A i) (hw : ∀ i,IsWeakNearUnanimity (w i))
    (hk : 3≤k) (hn : 3≤n) (hR : IsSubuniverse (productOperation w) R)
    (hα : IsKeyTuple R α) (hαessential : IsEssentialTuple R α)
    (hunique : ∀ i,∀ a ∈ R,∀ b ∈ R,(∀ l,l≠i → a l=b l) → a i=b i)
    (a : ∀ i,A i) (ha : a∈deletionHull R) (i j l : Fin n)
    (hij : i≠j) (hil : i≠l) (hjl : j≠l) (b : A i) (c : A j)
    (hfirst : Function.update a i b∈deletionHull R)
    (hsecond : Function.update a j c∈deletionHull R) :
    ∃ z : A l,Function.update (Function.update (Function.update a i b) j c) l z∈R := by
  classical
  let β := Function.update a i b
  let γ := Function.update a j c
  let δ := Function.update β j c
  obtain ⟨d,hd⟩ := (mem_deletionCylinder_iff a l).mp (Set.mem_iInter.mp ha l)
  obtain ⟨dβ,hdβ⟩ := (mem_deletionCylinder_iff β l).mp (Set.mem_iInter.mp hfirst l)
  obtain ⟨dγ,hdγ⟩ := (mem_deletionCylinder_iff γ l).mp (Set.mem_iInter.mp hsecond l)
  let m := k ^ (Nat.card (A i)).factorial
  have hm : 3 ≤ m := arityPowerTerm_three_le hk _
  let p : Fin m := ⟨0,by omega⟩
  let q : Fin m := ⟨1,by omega⟩
  have hpq : p≠q := by intro h; have hval := congrArg Fin.val h; change 0=1 at hval; omega
  let v := fun t => (arityPowerTerm k (Nat.card (A i)).factorial).operation (w t)
  have hv : ∀ t,IsWeakNearUnanimity (v t) := fun t => arityPowerTerm_isWeakNearUnanimity (hw t) _
  let rows : Fin m → ∀ t,A t := fun slot =>
    if slot=p then Function.update β l dβ else
    if slot=q then Function.update γ l dγ else Function.update a l d
  have hrows (slot : Fin m) : rows slot∈R := by
    dsimp only [rows]
    split_ifs <;> assumption
  let out := productOperation v rows
  have hout : out∈R := arityPowerTerm_table w hR _ rows hrows
  let ζ := Function.update δ l (out l)
  refine ⟨out l,?_⟩
  change ζ∈R
  by_contra hζ
  obtain ⟨f,hf,hfζ⟩ := hα.2 ζ hζ
  let Ω : ∀ t,A t → Carrier C t := fun t x => ⟨C.map t (f t x),⟨f t x,rfl⟩⟩
  have hΩ : ∀ row∈R,mapCoordinates Ω row∈relation C :=
    fun row hrow => project_mem C (hf row hrow)
  have hseedMap : mapCoordinates Ω ζ=project C α := by
    funext t
    apply Subtype.ext
    exact congrArg (C.map t) (congrFun hfζ t)
  have hseedKey := keyTuple_project C hα
  have hseedEssential := essentialTuple_project C hαessential
  let e : Fin 3 → Fin n := ![i,j,l]
  have he : Function.Injective e := three_distinct_injective i j l hij hil hjl
  obtain ⟨hpartialPath,houtside⟩ := threeCorner_mapped_partial_path Ω hΩ a i j l hij
    b c ha hfirst hsecond (out l) (project C α) hseedMap hseedEssential
  have hreadi := core_threeSection_neighbor_arityPower C w hw hk hn hR hα hαessential hunique
    (project C α) hseedKey Ω hΩ e he a ha 0 b hfirst houtside hpartialPath 0 p
  have hreadj := core_threeSection_neighbor_arityPower C w hw hk hn hR hα hαessential hunique
    (project C α) hseedKey Ω hΩ e he a ha 1 c hsecond houtside hpartialPath 0 q
  change Ω i (pointed (v i) p (a i) b)=Ω i b at hreadi
  change Ω j (pointed (v j) q (a j) c)=Ω j c at hreadj
  have hargsi : (fun slot => rows slot i)=oneException (a i) b p := by
    funext slot
    by_cases hsp : slot=p
    · simp [rows,β,γ,oneException,hsp,hil]
    · by_cases hsq : slot=q <;> simp [rows,β,γ,oneException,hsp,hsq,hil,hij,Ne.symm hpq]
  have hargsj : (fun slot => rows slot j)=oneException (a j) c q := by
    funext slot
    by_cases hsp : slot=p
    · simp [rows,β,γ,oneException,hsp,hjl,Ne.symm hij,hpq]
    · by_cases hsq : slot=q <;> simp [rows,β,γ,oneException,hsp,hsq,hjl,Ne.symm hpq]
  have hreadout : mapCoordinates Ω out=mapCoordinates Ω ζ := by
    funext t
    by_cases hti : t=i
    · subst t
      change Ω i (v i (fun slot => rows slot i))=Ω i (ζ i)
      rw [hargsi]
      change Ω i (pointed (v i) p (a i) b)=Ω i (ζ i)
      rw [hreadi]
      congr 1
      simp [ζ,δ,β,hil,hij]
    · by_cases htj : t=j
      · subst t
        change Ω j (v j (fun slot => rows slot j))=Ω j (ζ j)
        rw [hargsj]
        change Ω j (pointed (v j) q (a j) c)=Ω j (ζ j)
        rw [hreadj]
        congr 1
        simp [ζ,δ,hjl]
      · by_cases htl : t=l
        · subst t
          exact congrArg (Ω l) (Function.update_self _ _ _).symm
        · have hargs : (fun slot => rows slot t)=fun _ => a t := by
            funext slot
            by_cases hsp : slot=p <;> by_cases hsq : slot=q <;>
              simp [rows,β,γ,hsp,hsq,hti,htj,htl,Ne.symm hpq]
          change Ω t (v t (fun slot => rows slot t))=Ω t (ζ t)
          rw [hargs,(hv t).1]
          congr 1
          simp [ζ,δ,β,hti,htj,htl]
  have hbad := hΩ out hout
  rw [hreadout,hseedMap] at hbad
  exact hseedKey.1 hbad

theorem original_deletionHull_forward_square
    {n k : ℕ} {A : Fin n → Type} [∀ i,Finite (A i)]
    {R : Set (∀ i,A i)} {α : ∀ i,A i}
    (w : ∀ i,(Fin k → A i) → A i) (hw : ∀ i,IsWeakNearUnanimity (w i))
    (hk : 3≤k) (hn : 3≤n) (hR : IsSubuniverse (productOperation w) R)
    (hα : IsKeyTuple R α) (hαessential : IsEssentialTuple R α)
    (hunique : ∀ i,∀ a ∈ R,∀ b ∈ R,(∀ l,l≠i → a l=b l) → a i=b i)
    (a : ∀ i,A i) (ha : a∈deletionHull R) (i j : Fin n) (hij : i≠j)
    (b : A i) (c : A j)
    (hfirst : Function.update a i b∈deletionHull R)
    (hsecond : Function.update a j c∈deletionHull R) :
    Function.update (Function.update a i b) j c∈deletionHull R := by
  classical
  obtain ⟨C⟩ := exists_vectorRetraction R α
  apply Set.mem_iInter.mpr
  intro l
  apply (mem_deletionCylinder_iff _ l).mpr
  by_cases hli : l=i
  · subst l
    obtain ⟨d,hd⟩ := (mem_deletionCylinder_iff (Function.update a j c) i).mp
      (Set.mem_iInter.mp hsecond i)
    refine ⟨d,?_⟩
    rwa [Function.update_comm hij,Function.update_idem]
  · by_cases hlj : l=j
    · subst l
      obtain ⟨d,hd⟩ := (mem_deletionCylinder_iff (Function.update a i b) j).mp
        (Set.mem_iInter.mp hfirst j)
      exact ⟨d,by simpa only [Function.update_idem] using hd⟩
    · exact missing_corner_repair C w hw hk hn hR hα hαessential hunique a ha i j l
        hij (Ne.symm hli) (Ne.symm hlj) b c hfirst hsecond

end ImpDichotomy.CSP.Relations.CoordinateBlocks
