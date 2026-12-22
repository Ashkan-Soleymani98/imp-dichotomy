import ImpDichotomy.Algebra.SmoothDigraphReduction

/-!
# Directed powers and linked components

These are the compatible proper subalgebras used in the absorber-free
induction case of the smooth-digraph loop theorem.
-/

namespace ImpDichotomy.Algebra.SmoothDigraph

variable {D : Type} {k : ℕ}

theorem walk_forward_iff_relationPower (E : Set (D × D)) (n : ℕ) (a b : D) :
    Walk E (List.replicate n true) a b ↔ (a, b) ∈ relationPower E n := by
  induction n generalizing b with
  | zero => rfl
  | succ n ih =>
    have hrep : List.replicate (n + 1) true = List.replicate n true ++ [true] := by
      rw [List.replicate_add]
      rfl
    rw [hrep, walk_append]
    simp only [walk_singleton, Step, if_true, ih,
      relationPower, relationCompose, Set.mem_setOf_eq]

theorem relationPower_subdirect {E : Set (D × D)} (hE : IsSubdirect E) (n : ℕ) :
    IsSubdirect (relationPower E n) := by
  have h := pathRelation_subdirect hE (List.replicate n true)
  constructor
  · intro a
    obtain ⟨b, hab⟩ := h.1 a
    exact ⟨b, (walk_forward_iff_relationPower E n a b).mp hab⟩
  · intro b
    obtain ⟨a, hab⟩ := h.2 b
    exact ⟨a, (walk_forward_iff_relationPower E n a b).mp hab⟩

theorem reflTransGen_of_relationPower {S : Set (D × D)} {n : ℕ} {a b : D}
    (h : (a, b) ∈ relationPower S n) :
    Relation.ReflTransGen (fun x y => (x, y) ∈ S) a b := by
  induction n generalizing b with
  | zero =>
    change a = b at h
    subst b
    exact Relation.ReflTransGen.refl
  | succ n ih =>
    obtain ⟨c, hac, hcb⟩ := h
    exact (ih hac).tail hcb

def commonRelation (R : Set (D × D)) : Set (D × D) :=
  {ab | ∃ c, (ab.1, c) ∈ R ∧ (ab.2, c) ∈ R}

def linkedComponent (R : Set (D × D)) (a : D) : Set D :=
  {b | Relation.ReflTransGen (fun x y => (x, y) ∈ commonRelation R) a b}

theorem commonRelation_reflexive {R : Set (D × D)} (hR : IsSubdirect R) (a : D) :
    (a, a) ∈ commonRelation R := by
  obtain ⟨b, hab⟩ := hR.1 a
  exact ⟨b, hab, hab⟩

theorem commonRelation_symmetric {R : Set (D × D)} {a b : D}
    (h : (a, b) ∈ commonRelation R) : (b, a) ∈ commonRelation R := by
  obtain ⟨c, hac, hbc⟩ := h
  exact ⟨c, hbc, hac⟩

theorem commonRelation_compatible {t : (Fin k → D) → D} {R : Set (D × D)}
    (hR : CompatibleRelation t t R) : CompatibleRelation t t (commonRelation R) :=
  hR.compose hR.flip

theorem linkedComponent_nonempty (R : Set (D × D)) (a : D) : (linkedComponent R a).Nonempty :=
  ⟨a, Relation.ReflTransGen.refl⟩

theorem linkedComponent_step {R : Set (D × D)} {a b c : D}
    (hb : b ∈ linkedComponent R a) (hbc : (b, c) ∈ commonRelation R) :
    c ∈ linkedComponent R a := hb.tail hbc

theorem linkedComponent_isSubuniverse {t : (Fin k → D) → D} (ht : IsIdempotent t)
    {R : Set (D × D)} (hR : CompatibleRelation t t R) (hsub : IsSubdirect R) (a : D) :
    IsSubuniverse t (linkedComponent R a) := by
  classical
  intro b hb
  have hex (i : Fin k) : ∃ n, (a, b i) ∈ relationPower (commonRelation R) n :=
    exists_mem_relationPower_of_reflTransGen (hb i)
  choose n hn using hex
  let N : ℕ := ∑ i : Fin k, n i
  have hbound (i : Fin k) : n i ≤ N :=
    Finset.single_le_sum (fun j hj => Nat.zero_le (n j)) (Finset.mem_univ i)
  have hargs (i : Fin k) : (a, b i) ∈ relationPower (commonRelation R) N :=
    relationPower_mono (commonRelation_reflexive hsub) (hbound i) (hn i)
  have h := (commonRelation_compatible hR).power N (fun _ => a) b hargs
  rw [ht a] at h
  exact reflTransGen_of_relationPower h

theorem exists_proper_linkedComponent {R : Set (D × D)} (h : ¬ IsLinked R) :
    ∃ a : D, linkedComponent R a ≠ Set.univ := by
  classical
  by_contra hnone
  apply h
  intro a b
  have hfull : linkedComponent R a = Set.univ := by
    by_contra ha
    exact hnone ⟨a, ha⟩
  exact (show b ∈ linkedComponent R a from hfull.symm ▸ Set.mem_univ b)

theorem loop_of_full_relation [Nonempty D] {E : Set (D × D)} (hE : E = Set.univ) :
    ∃ a : D, (a, a) ∈ E := by
  let a : D := Classical.arbitrary D
  exact ⟨a, hE.symm ▸ Set.mem_univ (a, a)⟩

theorem full_of_linked_noAbsorbers [Fintype D]
    {t : (Fin k → D) → D} (ht : IsIdempotent t) {m : ℕ}
    (outer : AlgebraTerm k (Fin m)) (hm : 0 < m) (hTaylor : IsTaylor (outer.operation t))
    (hno : HasNoProperAbsorbing t) {R : Set (D × D)}
    (hR : CompatibleRelation t t R) (hsub : IsSubdirect R) (hlinked : IsLinked R) :
    R = Set.univ := by
  rcases finite_absorption_theorem ht ht outer hm hTaylor hR hsub hlinked with
    hfull | hleft | hright
  · exact hfull
  · obtain ⟨B, hBne, hBproper, hB⟩ := hleft
    exact False.elim (hBproper (hno B hBne hB))
  · obtain ⟨B, hBne, hBproper, hB⟩ := hright
    exact False.elim (hBproper (hno B hBne hB))

end ImpDichotomy.Algebra.SmoothDigraph
