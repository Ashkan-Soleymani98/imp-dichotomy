import ImpDichotomy.Complexity.MachineTableauAcceptance

/-!
# Initial, certificate-adjacency and accepting atoms of verifier tableaux

Arbitrary unary/binary fixed tables are names of the same fixed finite
language. Input bits select among those names; changing the input or
tableau dimensions never changes the language.
-/

namespace ImpDichotomy.Complexity.TableauCSP

open Turing TM2Micro
open scoped Classical

noncomputable def columnSet (tm : FinTM2) (R : Finset (PackedColumn tm)) : Finset (Value tm) :=
  R.image (Sum.inr : PackedColumn tm → Value tm)

noncomputable def columnPairs (tm : FinTM2) (R : Finset (Fin 2 → PackedColumn tm)) :
    Finset (Fin 2 → Value tm) := R.image (fun a j => Sum.inr (a j))

theorem mem_columnSet (tm : FinTM2) (R : Finset (PackedColumn tm)) (a : PackedColumn tm) :
    Sum.inr a ∈ columnSet tm R ↔ a ∈ R := by
  constructor
  · intro h
    obtain ⟨b,hb,heq⟩ := Finset.mem_image.mp h
    exact Sum.inr.inj heq ▸ hb
  · intro h
    exact Finset.mem_image.mpr ⟨a,h,rfl⟩

theorem mem_columnPairs (tm : FinTM2) (R : Finset (Fin 2 → PackedColumn tm))
    (a b : PackedColumn tm) : ![Sum.inr a,Sum.inr b] ∈ columnPairs tm R ↔ ![a,b] ∈ R := by
  constructor
  · intro h
    obtain ⟨p,hp,heq⟩ := Finset.mem_image.mp h
    have h0 : p 0 = a := Sum.inr.inj (congrFun heq 0)
    have h1 : p 1 = b := Sum.inr.inj (congrFun heq 1)
    have hp' : p = ![a,b] := by
      funext i
      fin_cases i
      · exact h0
      · exact h1
    exact hp' ▸ hp
  · intro h
    refine Finset.mem_image.mpr ⟨![a,b],h,?_⟩
    funext i
    fin_cases i <;> rfl

noncomputable def accepting (tm : FinTM2) (out : tm.Γ tm.k₁) : Finset (PackedColumn tm) :=
  Finset.univ.filter (fun a => unpackColumn tm a tm.k₁ = some out)

theorem mem_accepting (tm : FinTM2) (out : tm.Γ tm.k₁) (a : PackedColumn tm) :
    a ∈ accepting tm out ↔ unpackColumn tm a tm.k₁ = some out := by simp [accepting]

noncomputable def constrainedInstance (tm : FinTM2) (H T : ℕ) (initial : PackedControl tm)
    (allowed : Fin (H+1) → Finset (PackedColumn tm))
    (adjacent : Finset (Fin 2 → PackedColumn tm)) (pairs : List (Fin (H+1) × Fin (H+1)))
    (out : tm.Γ tm.k₁) : Instance (language tm) (Var H T) :=
  (structuralInstance tm H T).append
  ((⟨[atom tm (.unary {Sum.inl initial}) ![stateVar 0]]⟩ : Instance (language tm) (Var H T)).append
  ((family (fun i : Fin (H+1) => atom tm (.unary (columnSet tm (allowed i))) ![columnVar 0 i])).append
  ((⟨pairs.map (fun p => atom tm (.binary (columnPairs tm adjacent)) ![columnVar 0 p.1,columnVar 0 p.2])⟩ :
    Instance (language tm) (Var H T)).append
  ⟨[atom tm (.unary (columnSet tm (accepting tm out))) ![columnVar (Fin.last T) 0]]⟩)))

theorem constrained_assignment_solutions (tm : FinTM2) {H T : ℕ} (initial : PackedControl tm)
    (allowed : Fin (H+1) → Finset (PackedColumn tm))
    (adjacent : Finset (Fin 2 → PackedColumn tm)) (pairs : List (Fin (H+1) × Fin (H+1)))
    (out : tm.Γ tm.k₁) (P : FiniteTableau tm H T) :
    assignmentOf tm P ∈ (constrainedInstance tm H T initial allowed adjacent pairs out).Solutions ↔
      (P.unpack tm).WellFormed tm.m ∧ P.state 0 = initial ∧
      (∀ i, P.column 0 i ∈ allowed i) ∧
      (∀ p ∈ pairs, ![P.column 0 p.1,P.column 0 p.2] ∈ adjacent) ∧
      (P.unpack tm).Accepts tm out := by
  unfold constrainedInstance
  rw [Instance.mem_solutions_append, structural_assignment_solutions]
  simp only [Instance.mem_solutions_append, family_solutions, atom_satisfied_iff]
  have hsingle (R : Finset (Value tm)) (x : Var H T) :
      assignmentOf tm P ∈ (⟨[atom tm (.unary R) ![x]]⟩ : Instance (language tm) (Var H T)).Solutions ↔
        assignmentOf tm P x ∈ R := by
    constructor
    · intro h
      exact (atom_satisfied_iff tm (.unary R) ![x] _).mp (h _ List.mem_cons_self)
    · intro h c hc
      have heq : c = atom tm (.unary R) ![x] := List.mem_singleton.mp hc
      subst c
      exact (atom_satisfied_iff tm (.unary R) ![x] _).mpr h
  rw [hsingle,hsingle]
  simp only [Holds, Function.comp_def, assignmentOf, stateVar, columnVar, Finset.mem_singleton, Sum.inl.injEq,
    mem_columnSet, mem_accepting]
  have hpair (p : Fin (H+1) × Fin (H+1)) :
      Holds tm (.binary (columnPairs tm adjacent))
        (assignmentOf tm P ∘ ![columnVar 0 p.1,columnVar 0 p.2]) ↔
        ![P.column 0 p.1,P.column 0 p.2] ∈ adjacent := by
    have heq : assignmentOf tm P ∘ ![columnVar 0 p.1,columnVar 0 p.2] =
        ![Sum.inr (P.column 0 p.1),Sum.inr (P.column 0 p.2)] := by
      funext i
      fin_cases i <;> rfl
    change (assignmentOf tm P ∘ _) ∈ columnPairs tm adjacent ↔ _
    rw [heq]
    exact mem_columnPairs tm adjacent _ _
  constructor
  · rintro ⟨hw,hi,hallowed,hpairs,haccept⟩
    refine ⟨hw,hi,?_,?_,haccept⟩
    · intro i
      exact (mem_columnSet tm (allowed i) (P.column 0 i)).mp (hallowed i)
    · intro p hp
      exact (hpair p).mp ((atom_satisfied_iff tm _ _ _).mp (hpairs _ (List.mem_map.mpr ⟨p,hp,rfl⟩)))
  · rintro ⟨hw,hi,hallowed,hpairs,haccept⟩
    refine ⟨hw,hi,?_,?_,haccept⟩
    · intro i
      exact (mem_columnSet tm (allowed i) (P.column 0 i)).mpr (hallowed i)
    · intro c hc
      obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hc
      exact (atom_satisfied_iff tm _ _ _).mpr ((hpair p).mpr (hpairs p hp))

theorem constrained_satisfiable_iff (tm : FinTM2) (H T : ℕ) (initial : PackedControl tm)
    (allowed : Fin (H+1) → Finset (PackedColumn tm))
    (adjacent : Finset (Fin 2 → PackedColumn tm)) (pairs : List (Fin (H+1) × Fin (H+1))) (out : tm.Γ tm.k₁) :
    (constrainedInstance tm H T initial allowed adjacent pairs out).Solutions.Nonempty ↔
      ∃ P : FiniteTableau tm H T, (P.unpack tm).WellFormed tm.m ∧ P.state 0 = initial ∧
        (∀ i, P.column 0 i ∈ allowed i) ∧
        (∀ p ∈ pairs, ![P.column 0 p.1,P.column 0 p.2] ∈ adjacent) ∧ (P.unpack tm).Accepts tm out := by
  constructor
  · rintro ⟨assignment,h⟩
    have hs := (Instance.mem_solutions_append _ _ assignment).mp h |>.1
    obtain ⟨P,_,heq⟩ := structural_solution_is_tableau tm assignment hs
    rw [heq] at h
    exact ⟨P,(constrained_assignment_solutions tm initial allowed adjacent pairs out P).mp h⟩
  · rintro ⟨P,hP⟩
    exact ⟨assignmentOf tm P,(constrained_assignment_solutions tm initial allowed adjacent pairs out P).mpr hP⟩

end ImpDichotomy.Complexity.TableauCSP
