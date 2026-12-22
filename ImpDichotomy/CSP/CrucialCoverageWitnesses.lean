import ImpDichotomy.CSP.CrucialCoverageDeletion

/-! # Literal missing-fibre and all-weaker witnesses at maximal deletion -/

namespace ImpDichotomy.CSP.Relations.CoverageDeletion

variable {I V Z : Type} [DecidableEq I]

theorem exists_minimal_below [Finite I] (current : Finset I) (le : I→I→Prop)
    (hrefl : Reflexive le) (htrans : Transitive le) (target : I) (htarget : target∈current) :
    ∃i,Minimal current le i ∧ le i target := by
  classical
  let lower := fun i => current.filter (fun j => le j i)
  let candidates : Set I := {i | i∈current ∧ le i target}
  obtain ⟨i,hi,hmin⟩ := Set.exists_min_image candidates (fun j => (lower j).card) (Set.toFinite _)
    ⟨target,htarget,hrefl target⟩
  refine ⟨i,⟨hi.1,?_⟩,hi.2⟩
  intro j hj hji
  by_contra hn
  have hsub : lower j⊆lower i := by
    intro a ha
    obtain ⟨haC,haj⟩ := Finset.mem_filter.mp ha
    exact Finset.mem_filter.mpr ⟨haC,htrans haj hji⟩
  have hproper : lower j⊂lower i := Finset.ssubset_iff_subset_ne.mpr ⟨hsub,by
    intro heq
    have hii : i∈lower i := Finset.mem_filter.mpr ⟨hi.1,hrefl i⟩
    rw [←heq] at hii
    exact hn (Finset.mem_filter.mp hii).2⟩
  have hlt := Finset.card_lt_card hproper
  have hle := hmin j ⟨hj,htrans hji hi.2⟩
  omega

def Holds (current : Finset I) (predicate : I→Set V) (v : V) : Prop := ∀i∈current,v∈predicate i

theorem holds_iff_minimal [Finite I] (current : Finset I) (le : I→I→Prop)
    (hrefl : Reflexive le) (htrans : Transitive le) (predicate : I→Set V)
    (horder : ∀i j,le i j → predicate i⊆predicate j) (v : V) :
    Holds current predicate v ↔ ∀i,Minimal current le i → v∈predicate i := by
  constructor
  · intro h i hi
    exact h i hi.1
  · intro h j hj
    obtain ⟨i,hmin,hij⟩ := exists_minimal_below current le hrefl htrans j hj
    exact horder i j hij (h i hmin)

def Full (target : Set Z) (fibre : Z→Set V) (predicate : I→Set V) (current : Finset I) : Prop :=
  ∀z∈target,∃v∈fibre z,Holds current predicate v

theorem omitted_fibre (target : Set Z) (fibre : Z→Set V) (predicate : I→Set V)
    (current : Finset I) (h : ¬Full target fibre predicate current) :
    ∃z∈target,¬∃v∈fibre z,Holds current predicate v := by
  classical
  by_contra hn
  apply h
  intro z hz
  by_contra hv
  exact hn ⟨z,hz,hv⟩

theorem all_weaker_witness (available current : Finset I) (le : I→I→Prop)
    (predicate : I→Set V) (horder : ∀i j,le i j → predicate i⊆predicate j)
    (hup : Upward available current le) (target : Set Z) (fibre : Z→Set V)
    (i : I) (hi : Minimal current le i)
    (hfull : Full target fibre predicate (remove current le i))
    (z : Z) (hz : z∈target) (homit : ¬∃v∈fibre z,Holds current predicate v) :
    ∃v∈fibre z,v∉predicate i ∧
      (∀j,Minimal current le j → ¬(le j i ∧ le i j) → v∈predicate j) ∧
      (∀j∈available,le i j → ¬le j i → v∈predicate j) := by
  obtain ⟨v,hv,hholds⟩ := hfull z hz
  refine ⟨v,hv,?_,?_,?_⟩
  · intro hvi
    apply homit
    refine ⟨v,hv,?_⟩
    intro j hj
    by_cases heq : le j i ∧ le i j
    · exact horder i j heq.2 hvi
    · exact hholds j ((mem_remove current le i j).mpr ⟨hj,heq⟩)
  · intro j hj hne
    exact hholds j ((mem_remove current le i j).mpr ⟨hj.1,hne⟩)
  · intro j hj hij hnot
    apply hholds j
    apply (mem_remove current le i j).mpr
    exact ⟨hup.2 i hi.1 j hj hij,fun heq => hnot heq.1⟩

end ImpDichotomy.CSP.Relations.CoverageDeletion
