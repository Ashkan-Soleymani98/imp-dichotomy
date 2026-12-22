import ImpDichotomy.Complexity.IndependentCoordinateInvariant

/-!
# Whole finite-name image of the actual independent-coordinate fold

The actual learner's stored equations define exactly the projection onto
the supplied source names. Query correctness is required only for pins on
those allowed names, so malformed or unrelated machine names are outside
the semantic hypothesis.
-/

namespace ImpDichotomy.Complexity.IndependentCoordinateMachine

open Algebra CSP

variable {K C : Type} {p r : ℕ} [Fact p.Prime]

theorem PrefixInvariant.advance_invariant {R : Set (K → ZMod p)}
    {processed : List K} {state : State (K := K) (F := ZMod p) (C := C)}
    (h : PrefixInvariant R processed state)
    (alphabet : List (ZMod p)) (complete : ∀z,z∈alphabet)
    (solve : IndependentProjectionLearningMachine.Solve (K := K) (F := ZMod p) (C := C))
    (k : K) (hnew : k∉processed)
    (hr : 2≤r) (hR : IsSubuniverse (sumOperation (G := K → ZMod p) (k := r)) R)
    {allowed : Set K} (hquery : PinsCorrect R solve state.2.2 allowed)
    (hallowed : ∀a∈processed,a∈allowed) (hk : k∈allowed) :
    PrefixInvariant R (processed++[k]) (advance alphabet solve (k,state)) := by
  classical
  have hnames : ∀a∈state.1,a∈allowed := fun a ha => hallowed a (h.basis_subset ha)
  have hproj := h.projection_full k
  have hfull := full_iff_projection_full alphabet complete solve state k hr hR hproj hquery hnames hk
  have hrow := named_row_correct alphabet complete solve state k hr hR hproj hquery hnames hk
  by_cases hflag : full alphabet solve (k,state)=true
  · rw [advance,if_pos hflag]
    have hall := hfull.mp hflag
    refine ⟨?_,?_,?_,h.sound,?_,?_⟩
    · apply List.nodup_append.mpr
      refine ⟨h.basis_nodup,by simp,?_⟩
      intro a ha b hb hab
      have hsingle : a∈[k] := hab.symm ▸ hb
      have hak : a=k := List.mem_singleton.mp hsingle
      exact hnew (h.basis_subset (hak ▸ ha))
    · intro a ha
      rcases List.mem_append.mp ha with ha | ha
      · exact List.mem_append_left _ (h.basis_subset ha)
      · exact List.mem_append_right _ ha
    · intro v
      have hmem : (readNames state.1 v,v k)∈prefixProjection R state.1 k := by rw [hall]; trivial
      obtain ⟨a,ha,heq⟩ := hmem
      refine ⟨a,ha,?_⟩
      intro j hj
      rcases List.mem_append.mp hj with hj | hj
      · obtain ⟨i,rfl⟩ := List.mem_iff_get.mp hj
        exact congrFun (congrArg Prod.fst heq) i
      · have hjk : j=k := List.mem_singleton.mp hj
        subst j
        exact congrArg Prod.snd heq
    · intro v hv a ha hagree j hj
      rcases List.mem_append.mp hj with hj | hj
      · exact h.determines v hv a ha (fun q hq => hagree q (List.mem_append_left _ hq)) j hj
      · exact hagree j (List.mem_append_right _ hj)
    · intro rw hrw j hj
      exact List.mem_append_left _ (h.row_scope rw hrw hj)
  · rw [advance,if_neg hflag]
    have hproper : prefixProjection R state.1 k≠Set.univ := fun heq => hflag (hfull.mpr heq)
    obtain ⟨f,b,hgraph⟩ := PrimeAffine.exists_affine_graph_of_finite_sumClosed hr
      (prefixProjection_closed hR state.1 k) hproj hproper
    refine ⟨h.basis_nodup,fun a ha => List.mem_append_left _ (h.basis_subset ha),h.independent,?_,?_,?_⟩
    · intro a ha rw hrw
      rcases List.mem_cons.mp hrw with rfl | hrw
      · exact (hrow a).mpr ⟨a,ha,rfl⟩
      · exact h.sound a ha rw hrw
    · intro v hv a ha hagree j hj
      rcases List.mem_append.mp hj with hj | hj
      · exact h.determines v (fun rw hrw => hv rw (List.mem_cons_of_mem _ hrw)) a ha hagree j hj
      · have hjk : j=k := List.mem_singleton.mp hj
        subst j
        have hva : (readNames state.1 v,v k)∈prefixProjection R state.1 k :=
          (hrow v).mp (hv _ List.mem_cons_self)
        have haa : (readNames state.1 a,a k)∈prefixProjection R state.1 k := ⟨a,ha,rfl⟩
        have heq : readNames state.1 a=readNames state.1 v := by
          funext i
          exact hagree _ (List.get_mem _ i)
        exact ((hgraph _ _).mp haa).trans ((congrArg (fun u => f u+b) heq).trans ((hgraph _ _).mp hva).symm)
    · intro rw hrw j hj
      rcases List.mem_cons.mp hrw with rfl | hrw
      · change j∈k::state.1 at hj
        rcases List.mem_cons.mp hj with rfl | hj
        · exact List.mem_append_right _ (List.mem_singleton_self _)
        · exact List.mem_append_left _ (h.basis_subset hj)
      · exact List.mem_append_left _ (h.row_scope rw hrw hj)

theorem PrefixInvariant.initial {R : Set (K → ZMod p)} (hne : R.Nonempty) (context : C) :
    PrefixInvariant R [] ([],([],context)) := by
  refine ⟨by simp,by simp,?_,?_,?_,?_⟩
  · intro v
    obtain ⟨a,ha⟩ := hne
    exact ⟨a,ha,by intro j hj; cases hj⟩
  · intro a ha rw hrw
    cases hrw
  · intro v hv a ha hagree j hj
    cases hj
  · intro rw hrw
    cases hrw

theorem PrefixInvariant.fold_invariant {R : Set (K → ZMod p)}
    {processed : List K} {state : State (K := K) (F := ZMod p) (C := C)}
    (h : PrefixInvariant R processed state)
    (alphabet : List (ZMod p)) (complete : ∀z,z∈alphabet)
    (solve : IndependentProjectionLearningMachine.Solve (K := K) (F := ZMod p) (C := C))
    (xs : List K) (hnodup : (processed++xs).Nodup)
    (hr : 2≤r) (hR : IsSubuniverse (sumOperation (G := K → ZMod p) (k := r)) R)
    {allowed : Set K} (hquery : PinsCorrect R solve state.2.2 allowed)
    (hallowed : ∀a∈processed++xs,a∈allowed) :
    PrefixInvariant R (processed++xs) (FoldMachine.fold (advance alphabet solve) xs state) := by
  induction xs generalizing processed state with
  | nil => simpa only [List.append_nil,FoldMachine.fold_nil] using h
  | cons k xs ih =>
    have hnew : k∉processed := by
      have hd := (List.nodup_append.mp hnodup).2.2
      exact fun hk => hd k hk k List.mem_cons_self rfl
    have hnext := h.advance_invariant alphabet complete solve k hnew hr hR hquery
      (fun a ha => hallowed a (List.mem_append_left _ ha))
      (hallowed k (List.mem_append_right _ List.mem_cons_self))
    have hqueryNext : PinsCorrect R solve (advance alphabet solve (k,state)).2.2 allowed := by
      rw [advance_context]
      exact hquery
    have heq : processed++k::xs=(processed++[k])++xs := by simp only [List.append_assoc,List.singleton_append]
    rw [FoldMachine.fold_cons]
    rw [heq] at hnodup hallowed ⊢
    exact ih hnext hnodup hqueryNext hallowed

theorem run_prefixInvariant {R : Set (K → ZMod p)}
    (alphabet : List (ZMod p)) (complete : ∀z,z∈alphabet)
    (solve : IndependentProjectionLearningMachine.Solve (K := K) (F := ZMod p) (C := C))
    (names : List K) (context : C) (hnodup : names.Nodup) (hne : R.Nonempty)
    (hr : 2≤r) (hR : IsSubuniverse (sumOperation (G := K → ZMod p) (k := r)) R)
    (hquery : PinsCorrect R solve context {k | k∈names}) :
    PrefixInvariant R names (run alphabet solve (names,context)) := by
  simpa only [List.nil_append,run] using (PrefixInvariant.initial hne context).fold_invariant alphabet complete solve
    names (by simpa only [List.nil_append] using hnodup) hr hR hquery (fun _ h => h)

theorem run_rows_iff_projection {R : Set (K → ZMod p)}
    (alphabet : List (ZMod p)) (complete : ∀z,z∈alphabet)
    (solve : IndependentProjectionLearningMachine.Solve (K := K) (F := ZMod p) (C := C))
    (names : List K) (context : C) (hnodup : names.Nodup) (hne : R.Nonempty)
    (hr : 2≤r) (hR : IsSubuniverse (sumOperation (G := K → ZMod p) (k := r)) R)
    (hquery : PinsCorrect R solve context {k | k∈names}) (v : K → ZMod p) :
    RowsHold (run alphabet solve (names,context)).2.1 v ↔ ∃ a∈R,Agree names a v := by
  have h := run_prefixInvariant alphabet complete solve names context hnodup hne hr hR hquery
  constructor
  · intro hv
    obtain ⟨a,ha,hagree⟩ := h.independent v
    exact ⟨a,ha,h.determines v hv a ha hagree⟩
  · rintro ⟨a,ha,hagree⟩
    have hv : RowsHold (run alphabet solve (names,context)).2.1 a := h.sound a ha
    intro rw hrw
    have heq : readNames rw.1 a=readNames rw.1 v := by
      funext i
      exact hagree _ (h.row_scope rw hrw (List.get_mem _ i))
    have hrow := hv rw hrw
    unfold RowHolds at hrow ⊢
    rw [←heq]
    exact hrow

theorem checkedRun_flag_iff_nonempty {R : Set (K → ZMod p)}
    (alphabet : List (ZMod p))
    (solve : IndependentProjectionLearningMachine.Solve (K := K) (F := ZMod p) (C := C))
    (names : List K) (context : C)
    (hquery : PinsCorrect R solve context {k | k∈names}) :
    (checkedRun alphabet solve (names,context)).1=true ↔ R.Nonempty := by
  change solve ([],context)=true ↔ R.Nonempty
  exact (hquery [] (by intro pin hp; cases hp)).trans ⟨fun ⟨a,ha,_⟩ => ⟨a,ha⟩,
    fun ⟨a,ha⟩ => ⟨a,ha,by intro pin hp; cases hp⟩⟩

theorem checkedRun_rows_iff_projection {R : Set (K → ZMod p)}
    (alphabet : List (ZMod p)) (complete : ∀z,z∈alphabet)
    (solve : IndependentProjectionLearningMachine.Solve (K := K) (F := ZMod p) (C := C))
    (names : List K) (context : C) (hnodup : names.Nodup)
    (hr : 2≤r) (hR : IsSubuniverse (sumOperation (G := K → ZMod p) (k := r)) R)
    (hquery : PinsCorrect R solve context {k | k∈names}) (v : K → ZMod p) :
    (checkedRun alphabet solve (names,context)).1=true ∧
      RowsHold (checkedRun alphabet solve (names,context)).2.2.1 v ↔
        ∃ a∈R,Agree names a v := by
  have hflag := checkedRun_flag_iff_nonempty alphabet solve names context hquery
  constructor
  · rintro ⟨hf,hrows⟩
    have hne := hflag.mp hf
    have hs : solve ([],context)=true := hf
    simp only [checkedRun,hs,ite_true] at hrows
    exact (run_rows_iff_projection alphabet complete solve names context hnodup hne hr hR hquery v).mp hrows
  · intro hv
    have hne : R.Nonempty := ⟨hv.choose,hv.choose_spec.1⟩
    have hf := hflag.mpr hne
    refine ⟨hf,?_⟩
    have hs : solve ([],context)=true := hf
    simp only [checkedRun,hs,ite_true]
    exact (run_rows_iff_projection alphabet complete solve names context hnodup hne hr hR hquery v).mpr hv

theorem checkedRun_rows_iff_mem {R : Set (K → ZMod p)}
    (alphabet : List (ZMod p)) (complete : ∀z,z∈alphabet)
    (solve : IndependentProjectionLearningMachine.Solve (K := K) (F := ZMod p) (C := C))
    (names : List K) (context : C) (hnodup : names.Nodup) (hcover : ∀k,k∈names)
    (hr : 2≤r) (hR : IsSubuniverse (sumOperation (G := K → ZMod p) (k := r)) R)
    (hquery : PinsCorrect R solve context {k | k∈names}) (v : K → ZMod p) :
    (checkedRun alphabet solve (names,context)).1=true ∧
      RowsHold (checkedRun alphabet solve (names,context)).2.2.1 v ↔ v∈R := by
  rw [checkedRun_rows_iff_projection alphabet complete solve names context hnodup hr hR hquery v]
  constructor
  · rintro ⟨a,ha,hagree⟩
    have heq : a=v := funext (fun k => hagree k (hcover k))
    exact heq ▸ ha
  · exact fun hv => ⟨v,hv,fun _ _ => rfl⟩

end ImpDichotomy.Complexity.IndependentCoordinateMachine
