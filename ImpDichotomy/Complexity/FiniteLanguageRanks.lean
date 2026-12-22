import ImpDichotomy.Complexity.RestrictionRelationRanks
import ImpDichotomy.CSP.ScopedInstance

/-!
# Maximum intrinsic rank of an actual finite constraint list

Clause ranks are positive, including true nullaries. The empty list has
rank zero. Simultaneously replacing every old clause by strict children
therefore decreases the maximum even when every replacement list is empty.
The bound depends only on the fixed carrier and arity cap.
-/

namespace ImpDichotomy.Complexity.FiniteLanguageRanks

open FiniteRelationRanks

variable {α β : Type}

def maximum (f : α → ℕ) : List α → ℕ
  | [] => 0
  | a::as => max (f a) (maximum f as)

theorem le_maximum_of_mem (f : α → ℕ) {a : α} {as : List α} (ha : a∈as) :
    f a≤ maximum f as := by
  induction as with
  | nil => simp only [List.not_mem_nil] at ha
  | cons b bs ih =>
      rcases List.mem_cons.mp ha with rfl | ha
      · exact Nat.le_max_left _ _
      · exact (ih ha).trans (Nat.le_max_right _ _)

theorem maximum_le (f : α → ℕ) (as : List α) (bound : ℕ)
    (h : ∀ a∈as,f a≤bound) : maximum f as≤bound := by
  induction as with
  | nil => exact Nat.zero_le _
  | cons a as ih =>
      exact max_le (h a (List.mem_cons_self))
        (ih (fun b hb => h b (List.mem_cons_of_mem _ hb)))

theorem maximum_lt (f : α → ℕ) (as : List α) (bound : ℕ) (hb : 0<bound)
    (h : ∀ a∈as,f a<bound) : maximum f as<bound := by
  induction as with
  | nil => exact hb
  | cons a as ih =>
      exact max_lt (h a List.mem_cons_self)
        (ih (fun b hb => h b (List.mem_cons_of_mem _ hb)))

theorem strict_descendant_maximum (f : α → ℕ) (g : β → ℕ) (old : List α) (new : List β)
    (hne : old≠[]) (hpositive : ∀ a∈old,0<f a)
    (hchildren : ∀ b∈new,∃ a∈old,g b<f a) : maximum g new< maximum f old := by
  have hpos : 0< maximum f old := by
    obtain ⟨a,ha⟩ := List.exists_mem_of_ne_nil old hne
    exact (hpositive a ha).trans_le (le_maximum_of_mem f ha)
  apply maximum_lt _ _ _ hpos
  intro b hb
  obtain ⟨a,ha,hab⟩ := hchildren b hb
  exact hab.trans_le (le_maximum_of_mem f ha)

variable {X D : Type} [DecidableEq X] [Fintype D] [DecidableEq D]

def clauseRank (R : ℕ) (domains : CSP.Domains X D) (c : CSP.ScopedConstraint X D) : ℕ :=
  rank R (restrictTable c.table (fun i => domains i.val))+1

def languageRank (R : ℕ) (domains : CSP.Domains X D) (clauses : List (CSP.ScopedConstraint X D)) : ℕ :=
  maximum (clauseRank R domains) clauses

def bound (D : Type) [Fintype D] (R : ℕ) : ℕ := (R+1)*weight (D := D) R

theorem clauseRank_pos (R : ℕ) (domains : CSP.Domains X D) (c : CSP.ScopedConstraint X D) :
    0<clauseRank R domains c := Nat.succ_pos _

theorem clauseRank_le_bound (R : ℕ) (domains : CSP.Domains X D) (c : CSP.ScopedConstraint X D)
    (hc : c.scope.card≤R) : clauseRank R domains c≤bound D R := by
  have hlt := rank_lt_bound R (restrictTable c.table (fun i => domains i.val))
    (by simpa only [Fintype.card_coe] using hc)
  exact Nat.succ_le_of_lt hlt

theorem languageRank_le_bound (R : ℕ) (domains : CSP.Domains X D) (clauses : List (CSP.ScopedConstraint X D))
    (hclauses : ∀ c∈clauses,c.scope.card≤R) : languageRank R domains clauses≤bound D R :=
  maximum_le _ _ _ (fun c hc => clauseRank_le_bound R domains c (hclauses c hc))

theorem all_strict_children_drop (R : ℕ) (oldDomains newDomains : CSP.Domains X D)
    (old new : List (CSP.ScopedConstraint X D)) (hne : old≠[])
    (hchildren : ∀ d∈new,∃ c∈old,clauseRank R newDomains d<clauseRank R oldDomains c) :
    languageRank R newDomains new<languageRank R oldDomains old :=
  strict_descendant_maximum _ _ old new hne (fun c _ => clauseRank_pos R oldDomains c) hchildren

end ImpDichotomy.Complexity.FiniteLanguageRanks
