import ImpDichotomy.CSP.ConnectedPrimeExtensions

/-! # Exact prime extensions for false nullary constraints

A prime divisor of the WNU arity minus one makes its prime sum operation
idempotent. The extension with fresh value one has full first projection
and an empty zero section, including a zero-variable original instance.
-/

namespace ImpDichotomy.CSP.Relations

open Algebra

theorem exists_prime_idempotent_sum {k : ℕ} (hk : 3≤k) :
    ∃ p : ℕ,p.Prime ∧ IsIdempotent (sumOperation (G := ZMod p) (k := k)) := by
  obtain ⟨p,hp,hdiv⟩ := Nat.exists_prime_and_dvd (by omega : k-1≠1)
  have hcastZero : ((k-1 : ℕ) : ZMod p)=0 := (ZMod.natCast_eq_zero_iff _ _).mpr hdiv
  have hcast : (k : ZMod p)=1 := by
    have hsucc : k=(k-1)+1 := by omega
    calc
      (k : ZMod p)=(((k-1)+1 : ℕ) : ZMod p) := congrArg Nat.cast hsucc
      _ = 1 := by rw [Nat.cast_add,Nat.cast_one,hcastZero,zero_add]
  refine ⟨p,hp,?_⟩
  intro z
  change (∑ _ : Fin k,z)=z
  rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,hcast,one_mul]

theorem exists_prime_extension_of_empty {I : Type} {A : I→Type} {k : ℕ}
    [Nonempty (∀ i,A i)] (w : ∀ i,(Fin k→A i)→A i) (hk : 3≤k) :
    ∃ p : ℕ,p.Prime ∧ IsIdempotent (sumOperation (G := ZMod p) (k := k)) ∧
      ∃ ζ : Set ((∀ i,A i)×ZMod p),
        CompatibleRelation (productOperation w) (sumOperation (G := ZMod p) (k := k)) ζ ∧
        (∅ : Set (∀ i,A i))⊂Prod.fst '' ζ ∧ ∀ a,(a,0)∈ζ ↔ a∈(∅ : Set (∀ i,A i)) := by
  obtain ⟨p,hp,hid⟩ := exists_prime_idempotent_sum hk
  letI : Fact p.Prime := ⟨hp⟩
  let ζ : Set ((∀ i,A i)×ZMod p) := {r | r.2=1}
  refine ⟨p,hp,hid,ζ,?_,?_,?_⟩
  · intro a z haz
    change sumOperation z=1
    have hz : z=fun _ => 1 := funext haz
    rw [hz]
    exact hid 1
  · apply Set.ssubset_iff_subset_ne.mpr
    refine ⟨Set.empty_subset _,?_⟩
    intro heq
    obtain ⟨a⟩ := (inferInstance : Nonempty (∀ i,A i))
    have hmem : a∈Prod.fst '' ζ := ⟨(a,1),rfl,rfl⟩
    exact (Eq.to_iff (congrArg (fun S => a∈S) heq)).mpr hmem
  · intro a
    change (0 : ZMod p)=1 ↔ False
    exact iff_false_intro zero_ne_one

end ImpDichotomy.CSP.Relations

namespace ImpDichotomy.CSP.Heterogeneous.ForkData

open Algebra Relations

variable {X : Type} {A : X→Type} {m k : ℕ} {P : System X A m}
    [∀ j,DecidableEq (P.constraint j).Index] [∀ x,Finite (A x)]
    {w : ∀ x,(Fin k→A x)→A x}

theorem exists_prime_constraint_extension_of_linked_including_nullary
    (F : ForkData P w) (hcycle : P.IsPathCycleConsistent) (hconnected : F.IsConnected)
    (hlinked : P.IsLinked) (selected : Fin m)
    (hw : ∀ x,IsSpecialWeakNearUnanimity (w x)) (hk : 3≤k) :
    ∃ p : ℕ,p.Prime ∧ IsIdempotent (sumOperation (G := ZMod p) (k := k)) ∧
      ∃ ζ : Set ((∀ j,A ((P.constraint selected).scope j))×ZMod p),
        CompatibleRelation (Relations.productOperation (fun j => w ((P.constraint selected).scope j)))
          (sumOperation (G := ZMod p) (k := k)) ζ ∧
        (P.constraint selected).relation⊂Prod.fst '' ζ ∧
        ∀ a,(a,0)∈ζ ↔ a∈(P.constraint selected).relation := by
  classical
  cases isEmpty_or_nonempty (P.constraint selected).Index with
  | inl he =>
      letI := he
      have hempty : (P.constraint selected).relation=∅ := by
        apply Set.eq_empty_iff_forall_notMem.mpr
        intro a ha
        apply (F.critical selected).meet_irreducible.proper
        exact Set.eq_univ_of_forall (fun b => (Subsingleton.elim a b) ▸ ha)
      rw [hempty]
      exact exists_prime_extension_of_empty _ hk
  | inr hne =>
      obtain ⟨i⟩ := hne
      exact F.exists_prime_constraint_extension_of_linked hcycle hconnected hlinked selected i
        (hw _) (by omega)

end ImpDichotomy.CSP.Heterogeneous.ForkData
