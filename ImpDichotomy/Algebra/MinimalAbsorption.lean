import ImpDichotomy.Algebra.AbsorptionTheorem

/-!
# Minimal absorbers in compatible relations

Carrier restrictions, product absorption, and the linkedness properties in
Barto--Kozik Proposition 2.15.
-/

namespace ImpDichotomy.Algebra

variable {D E I : Type} {k : ℕ}

def productOperation (tD : (Fin k → D) → D) (tE : (Fin k → E) → E) :
    (Fin k → D × E) → D × E :=
  fun a => (tD (fun i => (a i).1), tE (fun i => (a i).2))

theorem eval_productOperation (tD : (Fin k → D) → D) (tE : (Fin k → E) → E)
    (term : AlgebraTerm k I) (a : I → D × E) :
    term.eval (productOperation tD tE) a =
      (term.eval tD (fun i => (a i).1), term.eval tE (fun i => (a i).2)) := by
  induction term with
  | var i => rfl
  | node children ih =>
    change (tD (fun i => ((children i).eval (productOperation tD tE) a).1),
      tE (fun i => ((children i).eval (productOperation tD tE) a).2)) = _
    simp only [ih, AlgebraTerm.eval]

theorem productOperation_idempotent
    {tD : (Fin k → D) → D} {tE : (Fin k → E) → E}
    (htD : IsIdempotent tD) (htE : IsIdempotent tE) :
    IsIdempotent (productOperation tD tE) := by
  rintro ⟨a, b⟩
  exact Prod.ext (htD a) (htE b)

theorem compatibleRelation_iff_isSubuniverse
    (tD : (Fin k → D) → D) (tE : (Fin k → E) → E) (R : Set (D × E)) :
    CompatibleRelation tD tE R ↔ IsSubuniverse (productOperation tD tE) R := by
  constructor
  · intro hR a ha
    exact hR (fun i => (a i).1) (fun i => (a i).2) ha
  · intro hR a b hab
    exact hR (fun i => (a i, b i)) hab

theorem IsSubuniverse.image_val
    {t : (Fin k → D) → D} {B : Set D} (hB : IsSubuniverse t B)
    {C : Set B} (hC : IsSubuniverse (restrictedOperation hB) C) :
    IsSubuniverse t (Subtype.val '' C) := by
  classical
  intro a ha
  choose b hb hab using ha
  refine ⟨restrictedOperation hB b, hC b hb, ?_⟩
  exact congrArg t (funext hab)

theorem Absorbs.image_val
    {t : (Fin k → D) → D} {B : Set D} (hB : IsSubuniverse t B)
    {C : Set B} (hC : Absorbs (restrictedOperation hB) Set.univ C) :
    Absorbs t B (Subtype.val '' C) := by
  classical
  obtain ⟨n, hn, term, hterm⟩ := hC.witness
  refine ⟨?_, hB, IsSubuniverse.image_val hB hC.closed, n, hn, term, ?_⟩
  · rintro b ⟨x, hx, rfl⟩
    exact x.property
  · intro a ha j hj
    let b : Fin n → B := fun i => ⟨a i, ha i⟩
    have hb (i : Fin n) (hi : i ≠ j) : b i ∈ C := by
      obtain ⟨x, hx, hxa⟩ := hj i hi
      have heq : x = b i := Subtype.ext hxa
      exact heq ▸ hx
    refine ⟨term.eval (restrictedOperation hB) b,
      hterm b (fun _ => Set.mem_univ _) j hb, ?_⟩
    exact eval_restrictedOperation hB term b

theorem IsMinimalAbsorbing.hasNoProperAbsorbing_restricted
    {t : (Fin k → D) → D} {A B : Set D} (hB : IsMinimalAbsorbing t A B) :
    HasNoProperAbsorbing (restrictedOperation hB.absorbs.closed) := by
  intro C hCne hC
  have hCimage : (Subtype.val '' C).Nonempty := hCne.image Subtype.val
  have hfull : Subtype.val '' C = B :=
    (isMinimalAbsorbing_iff.mp hB).2.2 _ hCimage (hC.image_val hB.absorbs.closed)
  apply Set.Subset.antisymm (Set.subset_univ _)
  intro b hb
  have hval : b.val ∈ Subtype.val '' C := hfull.symm ▸ b.property
  obtain ⟨c, hc, hcb⟩ := hval
  exact Subtype.ext hcb ▸ hc

theorem isTaylor_restrictedTerm
    {t : (Fin k → D) → D} {B : Set D} (hB : IsSubuniverse t B)
    {n : ℕ} (term : AlgebraTerm k (Fin n))
    (ht : IsTaylor (term.operation t)) :
    IsTaylor (term.operation (restrictedOperation hB)) := by
  constructor
  · intro a
    apply Subtype.ext
    simpa [AlgebraTerm.operation, eval_restrictedOperation] using ht.1 a.val
  · intro i
    obtain ⟨u, v, hu, hv, hidentity⟩ := ht.2 i
    refine ⟨u, v, hu, hv, ?_⟩
    intro a b
    apply Subtype.ext
    simpa [AlgebraTerm.operation, eval_restrictedOperation, apply_ite Subtype.val] using
      hidentity a.val b.val

theorem IsSubuniverse.prod
    {tD : (Fin k → D) → D} {tE : (Fin k → E) → E}
    {B : Set D} {C : Set E} (hB : IsSubuniverse tD B) (hC : IsSubuniverse tE C) :
    IsSubuniverse (productOperation tD tE) (B ×ˢ C) := by
  intro a ha
  exact ⟨hB _ (fun i => (ha i).1), hC _ (fun i => (ha i).2)⟩

theorem Absorbs.prod
    {tD : (Fin k → D) → D} {tE : (Fin k → E) → E}
    {B : Set D} {C : Set E}
    (hB : Absorbs tD Set.univ B) (hC : Absorbs tE Set.univ C) :
    Absorbs (productOperation tD tE) Set.univ (B ×ˢ C) := by
  classical
  obtain ⟨n, hn, outer, houter⟩ := hB.witness
  obtain ⟨m, hm, inner, hinner⟩ := hC.witness
  letI : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  letI : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  apply absorbs_of_indexed_term (Set.subset_univ _) (isSubuniverse_univ _)
    (hB.closed.prod hC.closed) (blockTerm outer inner)
  intro a ha p hp
  rw [eval_productOperation, eval_blockTerm, eval_blockTerm]
  constructor
  · apply houter _ (fun _ => Set.mem_univ _) p.1
    intro i hi
    apply hB.closed.term_mem inner
    intro j
    apply (hp (i, j) ?_).1
    intro hij
    exact hi (congrArg Prod.fst hij)
  · apply hC.closed.term_mem outer
    intro i
    apply hinner _ (fun _ => Set.mem_univ _) p.2
    intro j hj
    apply (hp (i, j) ?_).2
    intro hij
    exact hj (congrArg Prod.snd hij)

/-- Proposition 2.15(i): an absorbing subrelation of a linked compatible
relation is linked on its support. The path is moved through the absorbing
term one input coordinate at a time. -/
theorem Absorbs.linked_on_support
    {tD : (Fin k → D) → D} {tE : (Fin k → E) → E}
    (htD : IsIdempotent tD) {R S : Set (D × E)} (hlinked : IsLinked R)
    (hS : Absorbs (productOperation tD tE) R S)
    {a c : D} {b d : E} (hab : (a, b) ∈ S) (hcd : (c, d) ∈ S) :
    Relation.ReflTransGen
      (fun x y => ∃ z : E, (x, z) ∈ S ∧ (y, z) ∈ S) a c := by
  classical
  obtain ⟨n, hn, term, hterm⟩ := hS.witness
  let v (j : ℕ) : D := term.eval tD (fun i => if i.val < j then c else a)
  have hstep (j : ℕ) (hj : j < n) :
      Relation.ReflTransGen (fun x y => ∃ z : E, (x, z) ∈ S ∧ (y, z) ∈ S)
        (v j) (v (j + 1)) := by
    let pos : Fin n := ⟨j, hj⟩
    let f : D → D := fun x => term.eval tD
      (fun i => if i = pos then x else if i.val < j then c else a)
    let g : E → E := fun y => term.eval tE
      (fun i => if i = pos then y else if i.val < j then d else b)
    have hmap (x y : D) (hxy : ∃ z : E, (x, z) ∈ R ∧ (y, z) ∈ R) :
        ∃ z : E, (f x, z) ∈ S ∧ (f y, z) ∈ S := by
      obtain ⟨z, hxz, hyz⟩ := hxy
      have hmem (x : D) (hxz : (x, z) ∈ R) : (f x, g z) ∈ S := by
        let args : Fin n → D × E := fun i =>
          if i = pos then (x, z) else if i.val < j then (c, d) else (a, b)
        have hargs (i : Fin n) : args i ∈ R := by
          by_cases hi : i = pos
          · simpa only [args, if_pos hi] using hxz
          · by_cases hlt : i.val < j
            · simpa only [args, if_neg hi, if_pos hlt] using hS.subset hcd
            · simpa only [args, if_neg hi, if_neg hlt] using hS.subset hab
        have hexcept (i : Fin n) (hi : i ≠ pos) : args i ∈ S := by
          by_cases hlt : i.val < j
          · simpa only [args, if_neg hi, if_pos hlt] using hcd
          · simpa only [args, if_neg hi, if_neg hlt] using hab
        have h := hterm args hargs pos hexcept
        rw [eval_productOperation] at h
        simpa only [args, f, g, apply_ite Prod.fst, apply_ite Prod.snd] using h
      exact ⟨g z, hmem x hxz, hmem y hyz⟩
    have hpath := Relation.ReflTransGen.lift
      (p := fun x y => ∃ z : E, (x, z) ∈ S ∧ (y, z) ∈ S) f hmap (hlinked a c)
    have hfa : f a = v j := by
      apply congrArg (fun args => term.eval tD args)
      funext i
      by_cases hi : i = pos
      · subst i
        simp [pos]
      · simp only [if_neg hi]
    have hfc : f c = v (j + 1) := by
      apply congrArg (fun args => term.eval tD args)
      funext i
      by_cases hi : i = pos
      · subst i
        simp [pos]
      · have hne : i.val ≠ j := fun h => hi (Fin.ext h)
        have hiff : i.val < j ↔ i.val < j + 1 := by omega
        simp only [if_neg hi, hiff]
    simpa only [hfa, hfc] using hpath
  have hchain (j : ℕ) (hj : j ≤ n) :
      Relation.ReflTransGen (fun x y => ∃ z : E, (x, z) ∈ S ∧ (y, z) ∈ S)
        (v 0) (v j) := by
    induction j with
    | zero => exact .refl
    | succ j ih => exact (ih (by omega)).trans (hstep j (by omega))
  have hzero : v 0 = a := by
    simpa only [v, Nat.not_lt_zero, ↓reduceIte] using term.eval_constant htD a
  have hlast : v n = c := by
    have hargs : (fun i : Fin n => if i.val < n then c else a) = fun _ => c := by
      funext i
      exact if_pos i.isLt
    exact (congrArg (fun args => term.eval tD args) hargs).trans (term.eval_constant htD c)
  simpa only [hzero, hlast] using hchain n (le_refl _)

theorem restrictedRelation_inter_prod (R : Set (D × E)) (B : Set D) (C : Set E) :
    restrictedRelation ((B ×ˢ C) ∩ R) B C = restrictedRelation R B C := by
  ext ab
  change ((ab.1.val ∈ B ∧ ab.2.val ∈ C) ∧ (ab.1.val, ab.2.val) ∈ R) ↔ _
  exact ⟨fun h => h.2, fun h => ⟨⟨ab.1.property, ab.2.property⟩, h⟩⟩

/-- Support linkedness becomes ordinary linkedness after restricting the
carriers to subuniverses over which the absorbing relation is subdirect. -/
theorem isLinked_restrictedRelation_of_absorbs
    {tD : (Fin k → D) → D} {tE : (Fin k → E) → E}
    (htD : IsIdempotent tD) {R S : Set (D × E)} (hlinked : IsLinked R)
    (hS : Absorbs (productOperation tD tE) R S)
    {B : Set D} {C : Set E} (hSprod : S ⊆ B ×ˢ C)
    (hsub : IsSubdirect (restrictedRelation S B C)) :
    IsLinked (restrictedRelation S B C) := by
  classical
  intro a c
  obtain ⟨b, hab⟩ := hsub.1 a
  obtain ⟨d, hcd⟩ := hsub.1 c
  have hpath := Absorbs.linked_on_support htD hlinked hS hab hcd
  let f : D → B := fun x => if hx : x ∈ B then ⟨x, hx⟩ else a
  have hfval (x : D) (hx : x ∈ B) : (f x).val = x := by
    simp only [f, dif_pos hx]
  have hmap (x y : D) (hxy : ∃ z : E, (x, z) ∈ S ∧ (y, z) ∈ S) :
      ∃ z : C, (f x, z) ∈ restrictedRelation S B C ∧
        (f y, z) ∈ restrictedRelation S B C := by
    obtain ⟨z, hxz, hyz⟩ := hxy
    have hx := hSprod hxz
    have hy := hSprod hyz
    refine ⟨⟨z, hx.2⟩, ?_, ?_⟩
    · change ((f x).val, z) ∈ S
      rwa [hfval x hx.1]
    · change ((f y).val, z) ∈ S
      rwa [hfval y hy.1]
  have h := Relation.ReflTransGen.lift
    (p := fun x y : B => ∃ z : C, (x, z) ∈ restrictedRelation S B C ∧
      (y, z) ∈ restrictedRelation S B C) f hmap hpath
  have hfa : f a.val = a := Subtype.ext (hfval a.val a.property)
  have hfc : f c.val = c := Subtype.ext (hfval c.val c.property)
  simpa only [hfa, hfc] using h

/-- The product inclusion in Proposition 2.15(iii): intersecting minimal
absorbers in a linked subdirect relation yields their entire product. -/
theorem IsMinimalAbsorbing.product_subset_of_linked [Fintype D]
    {tD : (Fin k → D) → D} {tE : (Fin k → E) → E}
    (htD : IsIdempotent tD) (htE : IsIdempotent tE) {m : ℕ}
    (outer : AlgebraTerm k (Fin m)) (hm : 0 < m)
    (hTaylor : IsTaylor (outer.operation tD))
    {R : Set (D × E)} (hR : CompatibleRelation tD tE R)
    (hsub : IsSubdirect R) (hlinked : IsLinked R)
    {B : Set D} {C : Set E}
    (hB : IsMinimalAbsorbing tD Set.univ B)
    (hC : IsMinimalAbsorbing tE Set.univ C)
    (hne : ∃ a ∈ B, ∃ b ∈ C, (a, b) ∈ R) : B ×ˢ C ⊆ R := by
  classical
  letI : Nonempty B := hB.nonempty.to_subtype
  have hSabs : Absorbs (productOperation tD tE) R ((B ×ˢ C) ∩ R) :=
    (hB.absorbs.prod hC.absorbs).restrict_ambient (Set.subset_univ _)
      ((compatibleRelation_iff_isSubuniverse tD tE R).mp hR)
  have hsub' := IsMinimalAbsorbing.subdirect_restriction hR hsub hB hC hne
  have hsubS : IsSubdirect (restrictedRelation ((B ×ˢ C) ∩ R) B C) := by
    simpa only [restrictedRelation_inter_prod] using hsub'
  have hlinked' : IsLinked (restrictedRelation R B C) := by
    simpa only [restrictedRelation_inter_prod] using
      isLinked_restrictedRelation_of_absorbs htD hlinked hSabs Set.inter_subset_left hsubS
  have htB := restrictedOperation_idempotent hB.absorbs.closed htD
  have htC := restrictedOperation_idempotent hC.absorbs.closed htE
  have hnoB := hB.hasNoProperAbsorbing_restricted
  have hnoC := hC.hasNoProperAbsorbing_restricted
  obtain ⟨n, hn, term, hsurj⟩ := exists_coordinateSurjectiveTerm htB hnoB outer hm
    (isTaylor_restrictedTerm hB.absorbs.closed outer hTaylor)
  have hfull : restrictedRelation R B C = Set.univ :=
    relation_eq_univ_of_linked htB htC hnoB hnoC
      (hR.restrict hB.absorbs.closed hC.absorbs.closed) hsub' hlinked' hn term hsurj
  intro ab hab
  have hmem : (⟨ab.1, hab.1⟩, ⟨ab.2, hab.2⟩) ∈ restrictedRelation R B C :=
    hfull.symm ▸ Set.mem_univ _
  exact hmem

/-- Proposition 2.15(iv): every minimal absorber has a minimal partner on
the other side whose entire product is contained in the linked relation. -/
theorem IsMinimalAbsorbing.exists_partner [Fintype D] [Fintype E]
    {tD : (Fin k → D) → D} {tE : (Fin k → E) → E}
    (htD : IsIdempotent tD) (htE : IsIdempotent tE) {m : ℕ}
    (outer : AlgebraTerm k (Fin m)) (hm : 0 < m)
    (hTaylor : IsTaylor (outer.operation tD))
    {R : Set (D × E)} (hR : CompatibleRelation tD tE R)
    (hsub : IsSubdirect R) (hlinked : IsLinked R)
    {B : Set D} (hB : IsMinimalAbsorbing tD Set.univ B) :
    ∃ C : Set E, IsMinimalAbsorbing tE Set.univ C ∧ B ×ˢ C ⊆ R := by
  classical
  have hN : Absorbs tE Set.univ (rightNeighbors R B) :=
    hB.absorbs.rightNeighbors hR hsub
  have hNne : (rightNeighbors R B).Nonempty := by
    obtain ⟨a, ha⟩ := hB.nonempty
    obtain ⟨b, hab⟩ := hsub.1 a
    exact ⟨b, a, ha, hab⟩
  obtain ⟨C, hCN, hC⟩ := exists_minimalAbsorbing_subset hNne hN
  refine ⟨C, hC, hB.product_subset_of_linked htD htE outer hm hTaylor
    hR hsub hlinked hC ?_⟩
  obtain ⟨b, hb⟩ := hC.nonempty
  obtain ⟨a, ha, hab⟩ := hCN hb
  exact ⟨a, ha, b, hb, hab⟩

/-- The partner statement for a minimal absorber on the right. The Taylor
term can still be taken from the left factor. -/
theorem IsMinimalAbsorbing.exists_left_partner [Fintype D]
    {tD : (Fin k → D) → D} {tE : (Fin k → E) → E}
    (htD : IsIdempotent tD) (htE : IsIdempotent tE) {m : ℕ}
    (outer : AlgebraTerm k (Fin m)) (hm : 0 < m)
    (hTaylor : IsTaylor (outer.operation tD))
    {R : Set (D × E)} (hR : CompatibleRelation tD tE R)
    (hsub : IsSubdirect R) (hlinked : IsLinked R)
    {C : Set E} (hC : IsMinimalAbsorbing tE Set.univ C) :
    ∃ B : Set D, IsMinimalAbsorbing tD Set.univ B ∧ B ×ˢ C ⊆ R := by
  classical
  have hN : Absorbs tD Set.univ (leftNeighbors R C) :=
    hC.absorbs.leftNeighbors hR hsub
  have hNne : (leftNeighbors R C).Nonempty := by
    obtain ⟨b, hb⟩ := hC.nonempty
    obtain ⟨a, hab⟩ := hsub.2 b
    exact ⟨a, b, hb, hab⟩
  obtain ⟨B, hBN, hB⟩ := exists_minimalAbsorbing_subset hNne hN
  refine ⟨B, hB, hB.product_subset_of_linked htD htE outer hm hTaylor
    hR hsub hlinked hC ?_⟩
  obtain ⟨a, ha⟩ := hB.nonempty
  obtain ⟨b, hb, hab⟩ := hBN ha
  exact ⟨a, ha, b, hb, hab⟩

/-- Projection of an absorber of a subdirect relation absorbs the entire
corresponding factor. -/
theorem Absorbs.left_projection
    {tD : (Fin k → D) → D} {tE : (Fin k → E) → E}
    {R S : Set (D × E)} (hsub : IsSubdirect R)
    (hS : Absorbs (productOperation tD tE) R S) :
    Absorbs tD Set.univ (ImpDichotomy.Algebra.leftNeighbors S Set.univ) := by
  classical
  obtain ⟨n, hn, term, hterm⟩ := hS.witness
  have hclosed : IsSubuniverse tD (ImpDichotomy.Algebra.leftNeighbors S Set.univ) := by
    intro a ha
    choose b hb hab using ha
    exact ⟨tE b, Set.mem_univ _, hS.closed (fun i => (a i, b i)) hab⟩
  refine ⟨Set.subset_univ _, isSubuniverse_univ _, hclosed, n, hn, term, ?_⟩
  intro a ha j hj
  have hex (i : Fin n) : ∃ b : E, (a i, b) ∈ R ∧ (i ≠ j → (a i, b) ∈ S) := by
    by_cases hij : i = j
    · obtain ⟨b, hab⟩ := hsub.1 (a i)
      exact ⟨b, hab, fun h => False.elim (h hij)⟩
    · obtain ⟨b, hb, hab⟩ := hj i hij
      exact ⟨b, hS.subset hab, fun _ => hab⟩
  choose b hab habS using hex
  have h := hterm (fun i => (a i, b i)) hab j habS
  rw [eval_productOperation] at h
  exact ⟨term.eval tE b, Set.mem_univ _, h⟩

theorem Absorbs.right_projection
    {tD : (Fin k → D) → D} {tE : (Fin k → E) → E}
    {R S : Set (D × E)} (hsub : IsSubdirect R)
    (hS : Absorbs (productOperation tD tE) R S) :
    Absorbs tE Set.univ (ImpDichotomy.Algebra.rightNeighbors S Set.univ) := by
  classical
  obtain ⟨n, hn, term, hterm⟩ := hS.witness
  have hclosed : IsSubuniverse tE (ImpDichotomy.Algebra.rightNeighbors S Set.univ) := by
    intro b hb
    choose a ha hab using hb
    exact ⟨tD a, Set.mem_univ _, hS.closed (fun i => (a i, b i)) hab⟩
  refine ⟨Set.subset_univ _, isSubuniverse_univ _, hclosed, n, hn, term, ?_⟩
  intro b hb j hj
  have hex (i : Fin n) : ∃ a : D, (a, b i) ∈ R ∧ (i ≠ j → (a, b i) ∈ S) := by
    by_cases hij : i = j
    · obtain ⟨a, hab⟩ := hsub.2 (b i)
      exact ⟨a, hab, fun h => False.elim (h hij)⟩
    · obtain ⟨a, ha, hab⟩ := hj i hij
      exact ⟨a, hS.subset hab, fun _ => hab⟩
  choose a hab habS using hex
  have h := hterm (fun i => (a i, b i)) hab j habS
  rw [eval_productOperation] at h
  exact ⟨term.eval tD a, Set.mem_univ _, h⟩

/-- Proposition 2.15(iii), including minimality of the product as an absorber
of the original compatible linked subdirect relation. -/
theorem IsMinimalAbsorbing.prod_in_linked [Fintype D]
    {tD : (Fin k → D) → D} {tE : (Fin k → E) → E}
    (htD : IsIdempotent tD) (htE : IsIdempotent tE) {m : ℕ}
    (outer : AlgebraTerm k (Fin m)) (hm : 0 < m)
    (hTaylor : IsTaylor (outer.operation tD))
    {R : Set (D × E)} (hR : CompatibleRelation tD tE R)
    (hsub : IsSubdirect R) (hlinked : IsLinked R)
    {B : Set D} {C : Set E}
    (hB : IsMinimalAbsorbing tD Set.univ B)
    (hC : IsMinimalAbsorbing tE Set.univ C)
    (hne : ∃ a ∈ B, ∃ b ∈ C, (a, b) ∈ R) :
    IsMinimalAbsorbing (productOperation tD tE) R (B ×ˢ C) := by
  classical
  letI : Nonempty B := hB.nonempty.to_subtype
  have hprodsub := hB.product_subset_of_linked htD htE outer hm hTaylor
    hR hsub hlinked hC hne
  have hprodabs : Absorbs (productOperation tD tE) R (B ×ˢ C) := by
    have h := (hB.absorbs.prod hC.absorbs).restrict_ambient (Set.subset_univ R)
      ((compatibleRelation_iff_isSubuniverse tD tE R).mp hR)
    rwa [Set.inter_eq_left.mpr hprodsub] at h
  refine ⟨hB.nonempty.prod hC.nonempty, hprodabs, ?_⟩
  intro F hFne hF hFprod
  have hleft : leftNeighbors F Set.univ = B := by
    apply hB.minimal _
    · obtain ⟨⟨a, b⟩, hab⟩ := hFne
      exact ⟨a, b, Set.mem_univ _, hab⟩
    · exact hF.left_projection hsub
    · rintro a ⟨b, hb, hab⟩
      exact (hFprod hab).1
  have hright : rightNeighbors F Set.univ = C := by
    apply hC.minimal _
    · obtain ⟨⟨a, b⟩, hab⟩ := hFne
      exact ⟨b, a, Set.mem_univ _, hab⟩
    · exact hF.right_projection hsub
    · rintro b ⟨a, ha, hab⟩
      exact (hFprod hab).2
  have hFsub : IsSubdirect (restrictedRelation F B C) := by
    constructor
    · intro a
      have ha : a.val ∈ leftNeighbors F Set.univ := hleft.symm ▸ a.property
      obtain ⟨b, hb, hab⟩ := ha
      exact ⟨⟨b, (hFprod hab).2⟩, hab⟩
    · intro b
      have hb : b.val ∈ rightNeighbors F Set.univ := hright.symm ▸ b.property
      obtain ⟨a, ha, hab⟩ := hb
      exact ⟨⟨a, (hFprod hab).1⟩, hab⟩
  have hFlinked := isLinked_restrictedRelation_of_absorbs htD hlinked hF hFprod hFsub
  have htB := restrictedOperation_idempotent hB.absorbs.closed htD
  have htC := restrictedOperation_idempotent hC.absorbs.closed htE
  have hnoB := hB.hasNoProperAbsorbing_restricted
  have hnoC := hC.hasNoProperAbsorbing_restricted
  obtain ⟨n, hn, term, hsurj⟩ := exists_coordinateSurjectiveTerm htB hnoB outer hm
    (isTaylor_restrictedTerm hB.absorbs.closed outer hTaylor)
  have hFcompatible := (compatibleRelation_iff_isSubuniverse tD tE F).mpr hF.closed
  have hfull : restrictedRelation F B C = Set.univ :=
    relation_eq_univ_of_linked htB htC hnoB hnoC
      (hFcompatible.restrict hB.absorbs.closed hC.absorbs.closed)
      hFsub hFlinked hn term hsurj
  apply Set.Subset.antisymm hFprod
  intro ab hab
  have hmem : (⟨ab.1, hab.1⟩, ⟨ab.2, hab.2⟩) ∈ restrictedRelation F B C :=
    hfull.symm ▸ Set.mem_univ _
  exact hmem

end ImpDichotomy.Algebra
