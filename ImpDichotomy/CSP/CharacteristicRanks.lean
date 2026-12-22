import ImpDichotomy.CSP.CongruenceCharacteristics

/-!
# Antisymmetry and finite ranks for actual characteristic progress

The exact source comparison is antisymmetric on antichain-valued
characteristics.  On a finite algebra, the number of strict successors is
a concrete natural-number rank which decreases under strict progress.
This controls a single characteristic lineage.  Controlling the entire
population of duplicated variables still requires the separate source
population argument; no such bound is asserted here.
-/

namespace ImpDichotomy.CSP.CharacteristicOrder

variable {α : Type} [PartialOrder α]

theorem Secondary.antisymm {U S T : Set α} (hU : UpwardClosed U)
    (hS : InclusionAntichain S) (hT : InclusionAntichain T)
    (hST : Secondary U S T) (hTS : Secondary U T S) : S = T := by
  rcases (secondary_iff hU).mp hST with hST | hST <;>
    rcases (secondary_iff hU).mp hTS with hTS | hTS
  · exact hST.antisymm_of_antichains hS hT hTS
  · exact (hTS.2 (hST.diff_upwardClosed hU)).elim
  · exact (hST.2 (hTS.diff_upwardClosed hU)).elim
  · exact (hST.2 hTS.1).elim

def Valid (p : Characteristic α) : Prop := InclusionAntichain p.1 ∧ InclusionAntichain p.2

theorem Step.antisymm {mask : Set α → Set α} (hmask : ∀ S, UpwardClosed (mask S))
    {p q : Characteristic α} (hp : Valid p) (hq : Valid q)
    (hpq : Step mask p q) (hqp : Step mask q p) : p = q := by
  rcases hpq with hfirst | ⟨hfirst, hsecond⟩
  · exact (hfirst.2 hqp.first_le).elim
  · rcases hqp with hback | ⟨_, hback⟩
    · have hle : FamilyLe p.1 q.1 := hfirst ▸ FamilyLe.refl p.1
      exact (hback.2 hle).elim
    · apply Prod.ext hfirst
      have hback' : Secondary (mask p.1) q.2 p.2 := hfirst.symm ▸ hback
      exact hsecond.antisymm (hmask p.1) hp.2 hq.2 hback'

def StrictStep (mask : Set α → Set α) (p q : Characteristic α) : Prop :=
  Step mask p q ∧ ¬Step mask q p

theorem strictStep_iff_step_ne {mask : Set α → Set α} (hmask : ∀ S, UpwardClosed (mask S))
    {p q : Characteristic α} (hp : Valid p) (hq : Valid q) :
    StrictStep mask p q ↔ Step mask p q ∧ p ≠ q := by
  constructor
  · rintro ⟨hpq, hqp⟩
    exact ⟨hpq, fun heq => hqp (heq ▸ hpq)⟩
  · rintro ⟨hpq, hne⟩
    exact ⟨hpq, fun hqp => hne (hpq.antisymm hmask hp hq hqp)⟩

theorem StrictStep.irrefl (mask : Set α → Set α) (p : Characteristic α) : ¬StrictStep mask p p :=
  fun h => h.2 (Step.refl mask p)

theorem StrictStep.trans {mask : Set α → Set α} (hmask : ∀ S, UpwardClosed (mask S))
    {p q r : Characteristic α} (hpq : StrictStep mask p q) (hqr : StrictStep mask q r) :
    StrictStep mask p r :=
  ⟨hpq.1.trans hmask hqr.1, fun hrp => hpq.2 (hqr.1.trans hmask hrp)⟩

def strictSuccessors (mask : Set α → Set α) (p : Characteristic α) : Set (Characteristic α) :=
  {q | StrictStep mask p q}

theorem strictSuccessors_strict_subset {mask : Set α → Set α}
    (hmask : ∀ S, UpwardClosed (mask S)) {p q : Characteristic α} (hpq : StrictStep mask p q) :
    strictSuccessors mask q ⊂ strictSuccessors mask p := by
  refine Set.ssubset_iff_subset_ne.mpr ⟨fun _ hqr => hpq.trans hmask hqr, ?_⟩
  intro heq
  have hqq : q ∈ strictSuccessors mask q :=
    (Eq.to_iff (congrArg (fun S => q ∈ S) heq)).mpr hpq
  exact StrictStep.irrefl mask q hqq

noncomputable def progressRank [Finite α] (mask : Set α → Set α) (p : Characteristic α) : ℕ :=
  (strictSuccessors mask p).ncard

theorem progressRank_decreases [Finite α] {mask : Set α → Set α}
    (hmask : ∀ S, UpwardClosed (mask S)) {p q : Characteristic α} (hpq : StrictStep mask p q) :
    progressRank mask q < progressRank mask p :=
  Set.ncard_lt_ncard (strictSuccessors_strict_subset hmask hpq)

theorem progressRank_le [Finite α] (mask : Set α → Set α) (p : Characteristic α) :
    progressRank mask p ≤ Nat.card (Characteristic α) := by
  simpa only [Set.ncard_univ] using
    (Set.ncard_le_ncard (Set.subset_univ (strictSuccessors mask p)))

end ImpDichotomy.CSP.CharacteristicOrder

namespace ImpDichotomy.CSP.Heterogeneous.ForkData

open Algebra CharacteristicOrder

variable {X : Type} {A : X → Type} {m k : ℕ}
    {P : System X A m} [∀ j : Fin m, DecidableEq (P.constraint j).Index]
    {w : ∀ x, (Fin k → A x) → A x} (F : ForkData P w)

theorem characteristic_valid (x : X) : Valid (F.characteristic x) :=
  ⟨F.firstCharacteristic_antichain x, F.secondCharacteristic_antichain x⟩

end ImpDichotomy.CSP.Heterogeneous.ForkData
