import ImpDichotomy.LinearAlgebra.Echelon

/-! # Original-row provenance of the existing elimination algorithm

Tags record the original source row when a normalized pivot is first created.
Erasing tags is exactly `rowReduce`. Prefix spans are tracked modulo the
already cancelled pivot space; the residue retains an exact affine relation
to its source row. This stronger invariant is needed for original-minor bit
bounds, because full row-span equality alone does not bound echelon entries.
-/

namespace ImpDichotomy.LinearAlgebra

structure OriginPivot (n : ℕ) where
  basis : PivotRow n
  origin : Row n

def eraseOrigins {n : ℕ} (bs : List (OriginPivot n)) : List (PivotRow n) := bs.map OriginPivot.basis

def originRows {n : ℕ} (bs : List (OriginPivot n)) : List (Row n) := bs.map OriginPivot.origin

def insertOrigin {n : ℕ} (bs : List (OriginPivot n)) (residue original : Row n) : List (OriginPivot n) :=
  if hr : residue = 0 then bs
  else match bs with
    | [] => [⟨normalizeRow residue hr, original⟩]
    | b :: rest =>
      if (normalizeRow residue hr).pivot < b.basis.pivot then
        ⟨normalizeRow residue hr, original⟩ :: b :: rest
      else b :: insertOrigin rest (cancelPivot b.basis residue) original

def rowReduceOrigin {n : ℕ} : List (Row n) → List (OriginPivot n)
  | [] => []
  | r :: rs => insertOrigin (rowReduceOrigin rs) r r

@[simp]
theorem eraseOrigins_nil (n : ℕ) : eraseOrigins ([] : List (OriginPivot n)) = [] := rfl

@[simp]
theorem eraseOrigins_cons {n : ℕ} (b : OriginPivot n) (bs : List (OriginPivot n)) :
    eraseOrigins (b :: bs) = b.basis :: eraseOrigins bs := rfl

@[simp]
theorem originRows_nil (n : ℕ) : originRows ([] : List (OriginPivot n)) = [] := rfl

@[simp]
theorem originRows_cons {n : ℕ} (b : OriginPivot n) (bs : List (OriginPivot n)) :
    originRows (b :: bs) = b.origin :: originRows bs := rfl

@[simp]
theorem insertOrigin_zero {n : ℕ} (bs : List (OriginPivot n)) (original : Row n) :
    insertOrigin bs 0 original = bs := by simp [insertOrigin]

theorem insertOrigin_cons_before {n : ℕ} (b : OriginPivot n) (bs : List (OriginPivot n))
    (r original : Row n) (hr : r ≠ 0) (hlt : (normalizeRow r hr).pivot < b.basis.pivot) :
    insertOrigin (b :: bs) r original = ⟨normalizeRow r hr, original⟩ :: b :: bs := by
  rw [insertOrigin, dif_neg hr]
  exact if_pos hlt

theorem insertOrigin_cons_after {n : ℕ} (b : OriginPivot n) (bs : List (OriginPivot n))
    (r original : Row n) (hr : r ≠ 0) (hlt : ¬ (normalizeRow r hr).pivot < b.basis.pivot) :
    insertOrigin (b :: bs) r original = b :: insertOrigin bs (cancelPivot b.basis r) original := by
  rw [insertOrigin, dif_neg hr]
  exact if_neg hlt

theorem eraseOrigins_insertOrigin {n : ℕ} (bs : List (OriginPivot n)) (r original : Row n) :
    eraseOrigins (insertOrigin bs r original) = insertRow (eraseOrigins bs) r := by
  induction bs generalizing r with
  | nil =>
    by_cases hr : r = 0
    · subst r; simp
    · simp [insertOrigin, insertRow, hr, eraseOrigins]
  | cons b bs ih =>
    by_cases hr : r = 0
    · subst r; simp
    · by_cases hlt : (normalizeRow r hr).pivot < b.basis.pivot
      · rw [insertOrigin_cons_before _ _ _ _ hr hlt, eraseOrigins_cons, eraseOrigins_cons,
          insertRow_cons_before _ _ _ hr hlt]
      · rw [insertOrigin_cons_after _ _ _ _ hr hlt, eraseOrigins_cons, ih,
          eraseOrigins_cons, insertRow_cons_after _ _ _ hr hlt]

@[simp]
theorem eraseOrigins_rowReduceOrigin {n : ℕ} (rows : List (Row n)) :
    eraseOrigins (rowReduceOrigin rows) = rowReduce rows := by
  induction rows with
  | nil => rfl
  | cons r rs ih => rw [rowReduceOrigin, eraseOrigins_insertOrigin, ih, rowReduce]

theorem insertOrigin_origins {n : ℕ} (bs : List (OriginPivot n)) (r original : Row n)
    (b : OriginPivot n) (hb : b ∈ insertOrigin bs r original) :
    b.origin = original ∨ b ∈ bs := by
  induction bs generalizing r with
  | nil =>
    by_cases hr : r = 0
    · simp [insertOrigin, hr] at hb
    · have heq : b = ⟨normalizeRow r hr, original⟩ := by simpa [insertOrigin, hr] using hb
      exact Or.inl (heq ▸ rfl)
  | cons c cs ih =>
    by_cases hr : r = 0
    · exact Or.inr (by simpa [insertOrigin, hr] using hb)
    · by_cases hlt : (normalizeRow r hr).pivot < c.basis.pivot
      · rw [insertOrigin_cons_before _ _ _ _ hr hlt] at hb
        simp only [List.mem_cons] at hb
        rcases hb with rfl | hb
        · exact Or.inl rfl
        · exact Or.inr (List.mem_cons.mpr hb)
      · rw [insertOrigin_cons_after _ _ _ _ hr hlt] at hb
        simp only [List.mem_cons] at hb
        rcases hb with rfl | hb
        · exact Or.inr List.mem_cons_self
        · rcases ih (cancelPivot c.basis r) hb with h | h
          · exact Or.inl h
          · exact Or.inr (List.mem_cons_of_mem _ h)

theorem rowReduceOrigin_origins {n : ℕ} (rows : List (Row n))
    (b : OriginPivot n) (hb : b ∈ rowReduceOrigin rows) : b.origin ∈ rows := by
  induction rows with
  | nil => simp [rowReduceOrigin] at hb
  | cons r rs ih =>
    rcases insertOrigin_origins (rowReduceOrigin rs) r r b hb with h | h
    · exact List.mem_cons.mpr (Or.inl h)
    · exact List.mem_cons_of_mem _ (ih h)

/-- Prefix rows selected by their pivot coordinate. -/
def originPrefix {n : ℕ} (bs : List (OriginPivot n)) (q : Fin n) : List (OriginPivot n) :=
  bs.filter (fun b => decide (b.basis.pivot ≤ q))

/-- Equality of pivot-prefix and original-prefix spans modulo processed rows. -/
def PrefixSpanMod {n : ℕ} (H : Submodule ℚ (Row n)) (bs : List (OriginPivot n)) : Prop :=
  ∀ q : Fin n, H ⊔ pivotSpan (eraseOrigins (originPrefix bs q)) =
    H ⊔ rowSpan (originRows (originPrefix bs q))

theorem affine_span_mod {n : ℕ} (H : Submodule ℚ (Row n)) (r original : Row n)
    (h : r - original ∈ H) :
    H ⊔ Submodule.span ℚ {r} = H ⊔ Submodule.span ℚ {original} := by
  have hro : r ∈ H ⊔ Submodule.span ℚ {original} := by
    have hr' := Submodule.add_mem (H ⊔ Submodule.span ℚ {original})
      (Submodule.mem_sup_left h) (Submodule.mem_sup_right (Submodule.subset_span (Set.mem_singleton original)))
    simpa only [sub_add_cancel] using hr'
  have hor : original ∈ H ⊔ Submodule.span ℚ {r} := by
    have hr' := Submodule.sub_mem (H ⊔ Submodule.span ℚ {r})
      (Submodule.mem_sup_right (Submodule.subset_span (Set.mem_singleton r))) (Submodule.mem_sup_left h)
    have he : r - (r - original) = original := by abel
    simpa only [he] using hr'
  apply le_antisymm
  · exact sup_le le_sup_left ((Submodule.span_singleton_le_iff_mem _ _).mpr hro)
  · exact sup_le le_sup_left ((Submodule.span_singleton_le_iff_mem _ _).mpr hor)

@[simp]
theorem prefixSpanMod_nil {n : ℕ} (H : Submodule ℚ (Row n)) :
    PrefixSpanMod H ([] : List (OriginPivot n)) := by simp [PrefixSpanMod, originPrefix]

@[simp]
theorem originPrefix_cons_of_le {n : ℕ} (b : OriginPivot n) (bs : List (OriginPivot n))
    (q : Fin n) (h : b.basis.pivot ≤ q) : originPrefix (b :: bs) q = b :: originPrefix bs q := by
  simp [originPrefix, h]

@[simp]
theorem originPrefix_cons_of_gt {n : ℕ} (b : OriginPivot n) (bs : List (OriginPivot n))
    (q : Fin n) (h : q < b.basis.pivot) : originPrefix (b :: bs) q = originPrefix bs q := by
  simp [originPrefix, not_le.mpr h]

theorem originPrefix_eq_nil {n : ℕ} (bs : List (OriginPivot n)) (q : Fin n)
    (h : ∀ b ∈ bs, q < b.basis.pivot) : originPrefix bs q = [] := by
  apply List.eq_nil_iff_forall_not_mem.mpr
  intro b hb
  have hmem := List.mem_filter.mp hb
  exact (not_le.mpr (h b hmem.1)) (of_decide_eq_true hmem.2)

/-- Moving the first pivot into the already processed subspace preserves flags. -/
theorem prefixSpanMod_tail {n : ℕ} (H : Submodule ℚ (Row n))
    (b : OriginPivot n) (bs : List (OriginPivot n))
    (habove : ∀ c ∈ bs, b.basis.pivot < c.basis.pivot)
    (hflag : PrefixSpanMod H (b :: bs)) :
    H ⊔ Submodule.span ℚ {b.basis.row} = H ⊔ Submodule.span ℚ {b.origin} ∧
    PrefixSpanMod (H ⊔ Submodule.span ℚ {b.basis.row}) bs := by
  have hhead := hflag b.basis.pivot
  rw [originPrefix_cons_of_le _ _ _ le_rfl, originPrefix_eq_nil bs b.basis.pivot habove] at hhead
  simp only [eraseOrigins_cons, eraseOrigins_nil, pivotSpan_cons, pivotSpan_nil,
    originRows_cons, originRows_nil, rowSpan_cons, rowSpan_nil, sup_bot_eq] at hhead
  refine ⟨hhead, ?_⟩
  intro q
  by_cases hq : b.basis.pivot ≤ q
  · have h := hflag q
    rw [originPrefix_cons_of_le _ _ _ hq] at h
    simp only [eraseOrigins_cons, pivotSpan_cons, originRows_cons, rowSpan_cons] at h
    rw [← sup_assoc, ← sup_assoc, ← hhead] at h
    exact h
  · have hnil := originPrefix_eq_nil bs q (fun c hc => (lt_of_not_ge hq).trans (habove c hc))
    simp [hnil]

theorem sup_mod_congr {n : ℕ} (H A B C D : Submodule ℚ (Row n))
    (hab : H ⊔ A = H ⊔ B) (hcd : H ⊔ C = H ⊔ D) :
    H ⊔ (A ⊔ C) = H ⊔ (B ⊔ D) := by
  calc
    H ⊔ (A ⊔ C) = (H ⊔ A) ⊔ (H ⊔ C) := by simp [sup_left_comm, sup_comm]
    _ = (H ⊔ B) ⊔ (H ⊔ D) := by rw [hab, hcd]
    _ = H ⊔ (B ⊔ D) := by simp [sup_left_comm, sup_comm]

theorem prefixSpanMod_prepend {n : ℕ} (H : Submodule ℚ (Row n))
    (b : OriginPivot n) (bs : List (OriginPivot n))
    (hrow : H ⊔ Submodule.span ℚ {b.basis.row} = H ⊔ Submodule.span ℚ {b.origin})
    (hflag : PrefixSpanMod H bs) : PrefixSpanMod H (b :: bs) := by
  intro q
  by_cases hq : b.basis.pivot ≤ q
  · rw [originPrefix_cons_of_le _ _ _ hq, eraseOrigins_cons, pivotSpan_cons,
      originRows_cons, rowSpan_cons]
    exact sup_mod_congr _ _ _ _ _ hrow (hflag q)
  · rw [originPrefix_cons_of_gt _ _ _ (lt_of_not_ge hq)]
    exact hflag q

theorem prefixSpanMod_cons {n : ℕ} (H : Submodule ℚ (Row n))
    (b : OriginPivot n) (bs : List (OriginPivot n))
    (habove : ∀ c ∈ bs, b.basis.pivot < c.basis.pivot)
    (hhead : H ⊔ Submodule.span ℚ {b.basis.row} = H ⊔ Submodule.span ℚ {b.origin})
    (hflag : PrefixSpanMod (H ⊔ Submodule.span ℚ {b.basis.row}) bs) :
    PrefixSpanMod H (b :: bs) := by
  intro q
  by_cases hq : b.basis.pivot ≤ q
  · rw [originPrefix_cons_of_le _ _ _ hq, eraseOrigins_cons, pivotSpan_cons,
      originRows_cons, rowSpan_cons, ← sup_assoc, ← sup_assoc, ← hhead]
    exact hflag q
  · rw [originPrefix_cons_of_gt _ _ _ (lt_of_not_ge hq),
      originPrefix_eq_nil bs q (fun c hc => (lt_of_not_ge hq).trans (habove c hc))]
    simp

/-- Insertion preserves original-row flags, including recursive cancellations. -/
theorem insertOrigin_prefixSpanMod {n : ℕ} (bs : List (OriginPivot n))
    (H : Submodule ℚ (Row n)) (r original : Row n)
    (hechelon : Echelon (eraseOrigins bs)) (hflag : PrefixSpanMod H bs)
    (haffine : r - original ∈ H) : PrefixSpanMod H (insertOrigin bs r original) := by
  induction bs generalizing H r with
  | nil =>
    by_cases hr : r = 0
    · subst r; simp
    · rw [insertOrigin, dif_neg hr]
      apply prefixSpanMod_prepend H _ [] ?_ (prefixSpanMod_nil H)
      change H ⊔ Submodule.span ℚ {(normalizeRow r hr).row} = _
      rw [span_normalizeRow]
      exact affine_span_mod H r original haffine
  | cons b bs ih =>
    have hehead : ∀ c ∈ bs, b.basis.pivot < c.basis.pivot := by
      intro c hc
      exact (List.pairwise_cons.mp hechelon).1 c.basis (List.mem_map.mpr ⟨c, hc, rfl⟩)
    have hetail : Echelon (eraseOrigins bs) := (List.pairwise_cons.mp hechelon).2
    by_cases hr : r = 0
    · subst r; simp; exact hflag
    · by_cases hlt : (normalizeRow r hr).pivot < b.basis.pivot
      · rw [insertOrigin_cons_before _ _ _ _ hr hlt]
        apply prefixSpanMod_prepend H _ (b :: bs) ?_ hflag
        change H ⊔ Submodule.span ℚ {(normalizeRow r hr).row} = _
        rw [span_normalizeRow]
        exact affine_span_mod H r original haffine
      · rw [insertOrigin_cons_after _ _ _ _ hr hlt]
        obtain ⟨hhead, htail⟩ := prefixSpanMod_tail H b bs hehead hflag
        have hz : ∀ j : Fin n, j ≤ b.basis.pivot → cancelPivot b.basis r j = 0 := by
          apply cancelPivot_before
          intro j hj
          exact row_zero_before_normalize r hr j (hj.trans_le (le_of_not_gt hlt))
        have habove : ∀ c ∈ insertOrigin bs (cancelPivot b.basis r) original,
            b.basis.pivot < c.basis.pivot := by
          intro c hc
          have hbound := insertRow_pivots_above b.basis.pivot (eraseOrigins bs)
            (cancelPivot b.basis r) ?_ hz
          · apply hbound c.basis
            rw [← eraseOrigins_insertOrigin]
            exact List.mem_map.mpr ⟨c, hc, rfl⟩
          · intro p hp
            obtain ⟨tag, htag, heq⟩ := List.mem_map.mp hp
            simpa only [← heq] using hehead tag htag
        apply prefixSpanMod_cons H b _ habove hhead
        apply ih (H ⊔ Submodule.span ℚ {b.basis.row}) (cancelPivot b.basis r) hetail htail
        have h1 : r - original ∈ H ⊔ Submodule.span ℚ {b.basis.row} :=
          Submodule.mem_sup_left haffine
        have h2 : r b.basis.pivot • b.basis.row ∈ H ⊔ Submodule.span ℚ {b.basis.row} :=
          Submodule.mem_sup_right (Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton _)))
        have hsub := Submodule.sub_mem _ h1 h2
        have heq : cancelPivot b.basis r - original = (r - original) - r b.basis.pivot • b.basis.row := by
          simp only [cancelPivot]; abel
        rwa [← heq] at hsub

/-- Each pivot prefix spans exactly the same original input rows. -/
theorem rowReduceOrigin_prefixSpan {n : ℕ} (rows : List (Row n)) :
    PrefixSpanMod ⊥ (rowReduceOrigin rows) := by
  induction rows with
  | nil => exact prefixSpanMod_nil ⊥
  | cons r rs ih =>
    exact insertOrigin_prefixSpanMod (rowReduceOrigin rs) ⊥ r r
      (by simpa only [eraseOrigins_rowReduceOrigin] using rowReduce_echelon rs) ih (by simp)

end ImpDichotomy.LinearAlgebra
