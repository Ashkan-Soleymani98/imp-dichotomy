import ImpDichotomy.CSP.ComputedNonlinkedAlgebras

/-!
# Actual finite computed-component queries with smaller-only recursion

An explicit complete alphabet supplies seed values. Each actual query
uses the full computed BFS array intersected with pins and prunes only
unused declarations. The empty-pin guard checks all declared variables.
All correctness calls concern strictly smaller maximum domains.
-/

namespace ImpDichotomy.CSP.ScopedInstance

open Algebra

variable {D : Type} [Fintype D] [DecidableEq D] {n : ℕ}

def rawComputedPinnedQueries (P : ScopedInstance (Fin n) D) (G : Fin n→Finset D)
    (root : Fin n) (alphabet : List D) : List (ScopedInstance (Fin n) D) :=
  (alphabet.filter (fun c => decide (c∈P.domains root))).map (P.rawComputedPinnedInput G root)

theorem mem_rawComputedPinnedQueries (P : ScopedInstance (Fin n) D) (G : Fin n→Finset D)
    (root : Fin n) (alphabet : List D) (complete : ∀ c,c∈alphabet)
    (Q : ScopedInstance (Fin n) D) :
    Q∈P.rawComputedPinnedQueries G root alphabet ↔
      ∃ c∈P.domains root,P.rawComputedPinnedInput G root c=Q := by
  simp only [rawComputedPinnedQueries,List.mem_map,List.mem_filter,decide_eq_true_eq]
  constructor
  · rintro ⟨c,⟨_,hc⟩,hQ⟩
    exact ⟨c,hc,hQ⟩
  · rintro ⟨c,hc,hQ⟩
    exact ⟨c,⟨complete c,hc⟩,hQ⟩

theorem rawComputedPinnedQueries_length_le (P : ScopedInstance (Fin n) D) (G : Fin n→Finset D)
    (root : Fin n) (alphabet : List D) :
    (P.rawComputedPinnedQueries G root alphabet).length≤alphabet.length := by
  rw [rawComputedPinnedQueries,List.length_map]
  exact List.length_filter_le _ _

def solveRawComputedPinnedFromRoot (P : ScopedInstance (Fin n) D) (G : Fin n→Finset D)
    (root : Fin n) (alphabet : List D) (solve : ScopedInstance (Fin n) D→Bool) : Bool :=
  if ∀ y∈P.vars,(G y).Nonempty then (P.rawComputedPinnedQueries G root alphabet).any solve else false

def solveRawComputedPinned (P : ScopedInstance (Fin n) D) (G : Fin n→Finset D)
    (alphabet : List D) (solve : ScopedInstance (Fin n) D→Bool) : Bool :=
  match P.firstEligibleComponentRoot alphabet with
  | none => false
  | some root => P.solveRawComputedPinnedFromRoot G root alphabet solve

variable {r : ℕ} {w : (Fin r→D)→D} (P : ScopedInstance (Fin n) D)
    (hclosed : ∀ y,IsSubuniverse w (P.domains y : Set D))
    (htables : ∀ C∈P.constraints,IsSubuniverse (powerOperation w) (C.table : Set (C.scope→D)))
    (hr : 0<r) (hcycle : P.IsCycleConsistent) (hw : IsIdempotent w) (hnf : ¬P.IsFragmented)

include hclosed htables hr hcycle hw hnf in
theorem rawComputedPinnedQueries_smaller_closed (G : Fin n→Finset D)
    (hGclosed : ∀ y∈P.vars,IsSubuniverse w (G y : Set D))
    {root : Fin n} (hroot : P.Occurs root) {a b : D}
    (ha : a∈P.domains root) (hb : b∈P.domains root)
    (hab : ¬P.ValueConnected (root,a) (root,b))
    (alphabet : List D) (complete : ∀ c,c∈alphabet)
    (Q : ScopedInstance (Fin n) D) (hQ : Q∈P.rawComputedPinnedQueries G root alphabet) :
    Q.maxDomainSize<P.maxDomainSize ∧
      (∀ y,IsSubuniverse w (Q.domains y : Set D)) ∧
      (∀ C∈Q.constraints,IsSubuniverse (powerOperation w) (C.table : Set (C.scope→D))) := by
  obtain ⟨c,hc,rfl⟩ := (P.mem_rawComputedPinnedQueries G root alphabet complete Q).mp hQ
  exact ⟨P.rawComputedPinnedInput_maxDomainSize_lt G hcycle hnf hroot ha hb hab hc,
    P.rawComputedPinnedInput_domains_closed hclosed htables hr hcycle hw G hGclosed hroot hc,
    P.rawComputedPinnedInput_tables_closed htables G root c⟩

include hclosed htables hr hcycle hw hnf in
theorem solveRawComputedPinnedFromRoot_correct
    (G : Fin n→Finset D) (hG : ∀ y∈P.vars,G y⊆P.domains y)
    (hGclosed : ∀ y∈P.vars,IsSubuniverse w (G y : Set D))
    {root : Fin n} (hroot : P.Occurs root) {a b : D}
    (ha : a∈P.domains root) (hb : b∈P.domains root)
    (hab : ¬P.ValueConnected (root,a) (root,b))
    (alphabet : List D) (complete : ∀ c,c∈alphabet)
    (solve : ScopedInstance (Fin n) D→Bool)
    (hIH : ∀ Q : ScopedInstance (Fin n) D,Q.maxDomainSize<P.maxDomainSize →
      (∀ y,IsSubuniverse w (Q.domains y : Set D)) →
      (∀ C∈Q.constraints,IsSubuniverse (powerOperation w) (C.table : Set (C.scope→D))) →
      (solve Q=true ↔ Q.Solutions.Nonempty)) :
    P.solveRawComputedPinnedFromRoot G root alphabet solve=true ↔ (P.withDomains G).Solutions.Nonempty := by
  by_cases hGne : ∀ y∈P.vars,(G y).Nonempty
  · rw [solveRawComputedPinnedFromRoot,if_pos hGne,List.any_eq_true]
    have hcorrect (Q) (hQ : Q∈P.rawComputedPinnedQueries G root alphabet) := by
      obtain ⟨hmax,hdom,htab⟩ := P.rawComputedPinnedQueries_smaller_closed hclosed htables hr hcycle hw hnf
        G hGclosed hroot ha hb hab alphabet complete Q hQ
      exact hIH Q hmax hdom htab
    constructor
    · rintro ⟨Q,hQ,htrue⟩
      obtain ⟨c,hc,rfl⟩ := (P.mem_rawComputedPinnedQueries G root alphabet complete Q).mp hQ
      exact (P.pinned_satisfiable_iff_exists_rawComputedInput G hG hGne hnf hroot).mpr
        ⟨c,hc,(hcorrect _ hQ).mp htrue⟩
    · intro hsat
      obtain ⟨c,hc,hquery⟩ := (P.pinned_satisfiable_iff_exists_rawComputedInput G hG hGne hnf hroot).mp hsat
      have hQ := (P.mem_rawComputedPinnedQueries G root alphabet complete _).mpr ⟨c,hc,rfl⟩
      exact ⟨_,hQ,(hcorrect _ hQ).mpr hquery⟩
  · rw [solveRawComputedPinnedFromRoot,if_neg hGne]
    constructor
    · intro h; cases h
    · rintro ⟨row,hrow⟩
      exact False.elim (hGne (fun y hy => ⟨row ⟨y,hy⟩,hrow.1 ⟨y,hy⟩⟩))

include hclosed htables hr hcycle hw hnf in
theorem solveRawComputedPinned_correct (hnl : ¬P.IsLinked)
    (G : Fin n→Finset D) (hG : ∀ y∈P.vars,G y⊆P.domains y)
    (hGclosed : ∀ y∈P.vars,IsSubuniverse w (G y : Set D))
    (alphabet : List D) (complete : ∀ c,c∈alphabet)
    (solve : ScopedInstance (Fin n) D→Bool)
    (hIH : ∀ Q : ScopedInstance (Fin n) D,Q.maxDomainSize<P.maxDomainSize →
      (∀ y,IsSubuniverse w (Q.domains y : Set D)) →
      (∀ C∈Q.constraints,IsSubuniverse (powerOperation w) (C.table : Set (C.scope→D))) →
      (solve Q=true ↔ Q.Solutions.Nonempty)) :
    P.solveRawComputedPinned G alphabet solve=true ↔ (P.withDomains G).Solutions.Nonempty := by
  obtain ⟨root,hfirst⟩ := P.exists_firstEligibleComponentRoot alphabet complete hnl
  obtain ⟨hroot,a,ha,b,hb,hab⟩ := P.firstEligibleComponentRoot_some alphabet complete hfirst
  rw [solveRawComputedPinned,hfirst]
  exact P.solveRawComputedPinnedFromRoot_correct hclosed htables hr hcycle hw hnf
    G hG hGclosed hroot ha hb hab alphabet complete solve hIH

end ImpDichotomy.CSP.ScopedInstance
