import ImpDichotomy.Algebra.SmoothDigraphFinite

/-!
# Moving common balanced paths into absorbing smooth subgraphs

This is the term-interpolation argument of Barto--Kozik Claim 3.10. Each
row has the same oriented path; all but one row remain in the absorber.
Applying the actual absorption term columnwise keeps the resulting path
inside the absorber. Coordinates are then changed one at a time.
-/

namespace ImpDichotomy.Algebra.SmoothDigraph

variable {D I : Type} {k : ℕ}

def WalkOn (E : Set (D × D)) (C : Set D) : List Bool → D → D → Prop
  | [], a, b => a = b ∧ a ∈ C
  | dir :: path, a, b => a ∈ C ∧ ∃ c, Step E dir a c ∧ WalkOn E C path c b

theorem WalkOn.source_mem {E : Set (D × D)} {C : Set D}
    {path : List Bool} {a b : D} (h : WalkOn E C path a b) : a ∈ C := by
  cases path with
  | nil => exact h.2
  | cons _ _ => exact h.1

theorem WalkOn.target_mem {E : Set (D × D)} {C : Set D}
    {path : List Bool} {a b : D} (h : WalkOn E C path a b) : b ∈ C := by
  induction path generalizing a with
  | nil => exact h.1 ▸ h.2
  | cons dir path ih => obtain ⟨_, c, _, hcb⟩ := h; exact ih hcb

theorem WalkOn.forget {E : Set (D × D)} {C : Set D}
    {path : List Bool} {a b : D} (h : WalkOn E C path a b) : Walk E path a b := by
  induction path generalizing a with
  | nil => exact h.1
  | cons dir path ih =>
    obtain ⟨_, c, hac, hcb⟩ := h
    exact ⟨c, hac, ih hcb⟩

theorem WalkOn.of_restricted {E : Set (D × D)} {C : Set D}
    {path : List Bool} {a b : C} (h : Walk (restrictedRelation E C C) path a b) :
    WalkOn E C path a.val b.val := by
  induction path generalizing a with
  | nil => exact ⟨congrArg Subtype.val h, a.property⟩
  | cons dir path ih =>
    obtain ⟨c, hac, hcb⟩ := h
    refine ⟨a.property, c.val, ?_, ih hcb⟩
    cases dir <;> exact hac

theorem WalkOn.restrict {E : Set (D × D)} {C : Set D}
    {path : List Bool} {a b : D} (h : WalkOn E C path a b) :
    Walk (restrictedRelation E C C) path ⟨a, h.source_mem⟩ ⟨b, h.target_mem⟩ := by
  induction path generalizing a with
  | nil => exact Subtype.ext h.1
  | cons dir path ih =>
    obtain ⟨ha, c, hac, hcb⟩ := h
    refine ⟨⟨c, hcb.source_mem⟩, ?_, ih hcb⟩
    cases dir <;> exact hac

theorem WalkOn.append {E : Set (D × D)} {C : Set D}
    {p q : List Bool} {a b c : D} (h : WalkOn E C p a b) (h' : WalkOn E C q b c) :
    WalkOn E C (p ++ q) a c := by
  induction p generalizing a with
  | nil => exact h.1.symm ▸ h'
  | cons dir p ih =>
    obtain ⟨ha, d, had, hdb⟩ := h
    exact ⟨ha, d, had, ih hdb⟩

theorem WalkOn.reverse {E : Set (D × D)} {C : Set D}
    {path : List Bool} {a b : D} (h : WalkOn E C path a b) :
    WalkOn E C (reversePath path) b a := WalkOn.of_restricted h.restrict.reverse

theorem walkOn_balanced_refl {E : Set (D × D)} {C : Set D} (hC : SmoothOn E C)
    {path : List Bool} (hlen : algebraicLength path = 0) {a : D} (ha : a ∈ C) :
    WalkOn E C path a a :=
  WalkOn.of_restricted (balanced_refl ((smoothOn_restricted_iff E C).mp hC) hlen ⟨a, ha⟩)

def ZeroConnectedOn (E : Set (D × D)) (C : Set D) (a b : D) : Prop :=
  ∃ path, WalkOn E C path a b ∧ algebraicLength path = 0

theorem ZeroConnectedOn.refl (E : Set (D × D)) (C : Set D) {a : D} (ha : a ∈ C) :
    ZeroConnectedOn E C a a := ⟨[], ⟨rfl, ha⟩, rfl⟩

theorem ZeroConnectedOn.trans {E : Set (D × D)} {C : Set D} {a b c : D}
    (h : ZeroConnectedOn E C a b) (h' : ZeroConnectedOn E C b c) :
    ZeroConnectedOn E C a c := by
  obtain ⟨p, hp, hp0⟩ := h
  obtain ⟨q, hq, hq0⟩ := h'
  exact ⟨p ++ q, hp.append hq, by rw [algebraicLength_append, hp0, hq0]; rfl⟩

theorem ZeroConnectedOn.symm {E : Set (D × D)} {C : Set D} {a b : D}
    (h : ZeroConnectedOn E C a b) : ZeroConnectedOn E C b a := by
  obtain ⟨p, hp, hp0⟩ := h
  exact ⟨reversePath p, hp.reverse, by rw [algebraicLength_reversePath, hp0]; rfl⟩

theorem walkOn_term_of_one_exception {t : (Fin k → D) → D} {E : Set (D × D)}
    (hE : CompatibleRelation t t E) {C : Set D} (term : AlgebraTerm k I)
    (hterm : AbsorbsWith t Set.univ C term) (path : List Bool)
    (a b : I → D) (j : I) (hwalk : ∀ i, Walk E path (a i) (b i))
    (hinside : ∀ i, i ≠ j → WalkOn E C path (a i) (b i)) :
    WalkOn E C path (term.eval t a) (term.eval t b) := by
  classical
  induction path generalizing a with
  | nil =>
    exact ⟨congrArg (fun args => term.eval t args) (funext hwalk),
      hterm a (fun _ => Set.mem_univ _) j (fun i hi => (hinside i hi).source_mem)⟩
  | cons dir path ih =>
    have hex (i : I) : ∃ c, Step E dir (a i) c ∧ Walk E path c (b i) ∧
        (i ≠ j → WalkOn E C path c (b i)) := by
      by_cases hij : i = j
      · obtain ⟨c, hac, hcb⟩ := hwalk i
        exact ⟨c, hac, hcb, fun hne => False.elim (hne hij)⟩
      · obtain ⟨_, c, hac, hcb⟩ := hinside i hij
        exact ⟨c, hac, hcb.forget, fun _ => hcb⟩
    choose c hac hcb hinside' using hex
    refine ⟨hterm a (fun _ => Set.mem_univ _) j
      (fun i hi => (hinside i hi).source_mem), term.eval t c, ?_, ih c hcb hinside'⟩
    cases dir
    · exact hE.term_mem term c a hac
    · exact hE.term_mem term a c hac

/-- The coordinate-by-coordinate interpolation in Claim 3.10. -/
theorem absorbing_zeroConnected {t : (Fin k → D) → D} (ht : IsIdempotent t)
    {E : Set (D × D)} (hE : CompatibleRelation t t E) {C : Set D}
    (hC : Absorbs t Set.univ C) (hsmC : SmoothOn E C)
    {path : List Bool} (hlen : algebraicLength path = 0)
    (hpath : ∀ a ∈ C, ∀ b ∈ C, Walk E path a b)
    {a b : D} (ha : a ∈ C) (hb : b ∈ C) : ZeroConnectedOn E C a b := by
  classical
  obtain ⟨n, hn, term, hterm⟩ := hC.witness
  let v (j : ℕ) : D := term.eval t (fun i : Fin n => if i.val < j then b else a)
  have hloopa : WalkOn E C path a a := walkOn_balanced_refl hsmC hlen ha
  have hloopb : WalkOn E C path b b := walkOn_balanced_refl hsmC hlen hb
  have hstep (j : ℕ) (hj : j < n) : ZeroConnectedOn E C (v j) (v (j + 1)) := by
    let pos : Fin n := ⟨j, hj⟩
    let start : Fin n → D := fun i => if i = pos then a else if i.val < j then b else a
    let finish : Fin n → D := fun i => if i = pos then b else if i.val < j then b else a
    have hinside (i : Fin n) (hi : i ≠ pos) : WalkOn E C path (start i) (finish i) := by
      by_cases hlt : i.val < j
      · simpa only [start, finish, if_neg hi, if_pos hlt] using hloopb
      · simpa only [start, finish, if_neg hi, if_neg hlt] using hloopa
    have hrows (i : Fin n) : Walk E path (start i) (finish i) := by
      by_cases hi : i = pos
      · simpa only [start, finish, if_pos hi] using hpath a ha b hb
      · exact (hinside i hi).forget
    have hmove := walkOn_term_of_one_exception hE term hterm path start finish pos hrows hinside
    have hstart : term.eval t start = v j := by
      apply congrArg (fun args => term.eval t args)
      funext i
      by_cases hi : i = pos
      · subst i; simp [start, pos]
      · simp only [start, if_neg hi]
    have hfinish : term.eval t finish = v (j + 1) := by
      apply congrArg (fun args => term.eval t args)
      funext i
      by_cases hi : i = pos
      · subst i; simp [finish, pos]
      · have hne : i.val ≠ j := fun h => hi (Fin.ext h)
        have hiff : i.val < j ↔ i.val < j + 1 := by omega
        simp only [finish, if_neg hi, hiff]
    exact ⟨path, hstart ▸ hfinish ▸ hmove, hlen⟩
  have hchain (j : ℕ) (hj : j ≤ n) : ZeroConnectedOn E C (v 0) (v j) := by
    induction j with
    | zero =>
      apply ZeroConnectedOn.refl E C
      simpa only [v, Nat.not_lt_zero, ↓reduceIte, term.eval_constant ht a] using ha
    | succ j ih => exact (ih (by omega)).trans (hstep j (by omega))
  have hzero : v 0 = a := by
    simpa only [v, Nat.not_lt_zero, ↓reduceIte] using term.eval_constant ht a
  have hlast : v n = b := by
    have hargs : (fun i : Fin n => if i.val < n then b else a) = fun _ => b := by
      funext i
      exact if_pos i.isLt
    exact (congrArg (fun args => term.eval t args) hargs).trans (term.eval_constant ht b)
  simpa only [hzero, hlast] using hchain n (le_refl _)

theorem algebraicLengthOne_restricted_of_zeroConnected {E : Set (D × D)} {C : Set D}
    (hCne : C.Nonempty) (hsmC : SmoothOn E C)
    (hconn : ∀ a ∈ C, ∀ b ∈ C, ZeroConnectedOn E C a b) :
    AlgebraicLengthOne (restrictedRelation E C C) := by
  obtain ⟨a, ha⟩ := hCne
  obtain ⟨b, hb, hab⟩ := (hsmC a ha).1
  obtain ⟨path, hpath, hlen⟩ := hconn b hb a ha
  have hedge : Walk (restrictedRelation E C C) [true] (⟨a, ha⟩ : C) ⟨b, hb⟩ :=
    (walk_singleton _ _ _ _).mpr hab
  refine ⟨⟨a, ha⟩, [true] ++ path, hedge.append hpath.restrict, ?_⟩
  simp [algebraicLength, hlen]

end ImpDichotomy.Algebra.SmoothDigraph
