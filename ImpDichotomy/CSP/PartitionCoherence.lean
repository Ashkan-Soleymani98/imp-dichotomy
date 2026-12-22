import ImpDichotomy.CSP.PartitionPropagation

/-!
# Solution-label coherence of checked partition propagation

An assignment respecting the used binary edges stays in the same labelled
block at every partitioned variable. The edge-soundness requirement is local:
only edges whose endpoints are partitioned in a supplied final state need be
sound. This permits applying the invariant to solutions of the projection
onto the final partitioned variables, rather than only to full solutions.
-/

namespace ImpDichotomy.CSP

variable {X D : Type} [DecidableEq X] [DecidableEq D]
  {domains : Domains X D} {t : ℕ}

def PartitionState.Aligns (R : Set (X → D)) (root : X)
    (Froot : FinitePartition (domains root) t) (s : PartitionState domains t) : Prop :=
  ∀ φ ∈ R, ∀ i, φ root ∈ Froot.blocks i →
    ∀ x F, s x = some F → φ x ∈ F.blocks i

def PartitionEdge.SoundOn (H : PartitionState domains t) (R : Set (X → D))
    (e : PartitionEdge domains) : Prop :=
  ∀ Fs Ft, H e.source = some Fs → H e.target = some Ft →
    ∀ φ ∈ R, (φ e.source, φ e.target) ∈ e.relation

theorem apply_transfer_aligns {R : Set (X → D)} {root : X}
    {Froot : FinitePartition (domains root) t} {s : PartitionState domains t}
    (e : PartitionEdge domains) (F : FinitePartition (domains e.source) t)
    (hs : s e.source = some F) (ht : s e.target = none) (hcheck : e.check F = true)
    (halign : s.Aligns R root Froot)
    (hsound : ∀ φ ∈ R, (φ e.source, φ e.target) ∈ e.relation) :
    (applyPartitionUpdate (⟨e.target, e.transfer F hcheck, ht⟩ : PartitionUpdate s)).Aligns R root Froot := by
  intro φ hφ i hi x F' hx
  by_cases hxt : x = e.target
  · subst x
    rw [applyPartitionUpdate_target] at hx
    cases Option.some.inj hx
    apply (mem_partitionImages F e.relation i (φ e.target)).mpr
    exact ⟨φ e.source, halign φ hφ i hi e.source F hs, hsound φ hφ⟩
  · rw [applyPartitionUpdate_other _ hxt] at hx
    exact halign φ hφ i hi x F' hx

theorem edgePartitionUpdate_aligns {R : Set (X → D)} {root : X}
    {Froot : FinitePartition (domains root) t} {s H : PartitionState domains t}
    (e : PartitionEdge domains) (halign : s.Aligns R root Froot) (hsound : e.SoundOn H R)
    (u : PartitionUpdate s) (hu : edgePartitionUpdate e s = some u)
    (hbound : (applyPartitionUpdate u).Extends H) :
    (applyPartitionUpdate u).Aligns R root Froot := by
  unfold edgePartitionUpdate at hu
  cases hs : s e.source with
  | none => simp only [hs] at hu; cases hu
  | some F =>
      simp only [hs] at hu
      split_ifs at hu with htarget hcheck
      cases Option.some.inj hu
      apply apply_transfer_aligns e F hs _ hcheck halign
      apply hsound F (e.transfer F hcheck)
      · exact hbound _ _ (applyPartitionUpdate_extends _ _ _ hs)
      · exact hbound _ _ (applyPartitionUpdate_target _)

theorem findPartitionUpdate_aligns {R : Set (X → D)} {root : X}
    {Froot : FinitePartition (domains root) t} {s H : PartitionState domains t}
    (edges : List (PartitionEdge domains)) (halign : s.Aligns R root Froot)
    (hsound : ∀ e ∈ edges, e.SoundOn H R)
    (u : PartitionUpdate s) (hu : findPartitionUpdate edges s = some u)
    (hbound : (applyPartitionUpdate u).Extends H) :
    (applyPartitionUpdate u).Aligns R root Froot := by
  induction edges with
  | nil => simp [findPartitionUpdate] at hu
  | cons e es ih =>
      cases he : edgePartitionUpdate e s with
      | some v =>
          have hv : v = u := Option.some.inj (by simpa [findPartitionUpdate, he] using hu)
          subst v
          exact edgePartitionUpdate_aligns e halign (hsound e (by simp)) u he hbound
      | none =>
          apply ih (fun e' he' => hsound e' (List.mem_cons_of_mem _ he'))
          exact (by simpa [findPartitionUpdate, he] using hu)

variable [Fintype X]

omit [Fintype X] in
theorem propagatePartitionState_aligns {R : Set (X → D)} {root : X}
    {Froot : FinitePartition (domains root) t} {H : PartitionState domains t}
    (edges : List (PartitionEdge domains)) (fuel : ℕ) (s : PartitionState domains t)
    (halign : s.Aligns R root Froot) (hsound : ∀ e ∈ edges, e.SoundOn H R)
    (hbound : (propagatePartitionState edges fuel s).state.Extends H) :
    (propagatePartitionState edges fuel s).state.Aligns R root Froot := by
  induction fuel generalizing s with
  | zero => exact halign
  | succ fuel ih =>
      cases hu : findPartitionUpdate edges s with
      | none => simpa [propagatePartitionState, hu] using halign
      | some u =>
          have hb : (propagatePartitionState edges fuel (applyPartitionUpdate u)).state.Extends H := by
            simpa [propagatePartitionState, hu] using hbound
          have hb' : (applyPartitionUpdate u).Extends H :=
            (propagatePartitionState_extends edges fuel _).trans hb
          have ha := findPartitionUpdate_aligns edges halign hsound u hu hb'
          simpa [propagatePartitionState, hu] using ih _ ha hb

theorem stabilizePartitions_aligns {R : Set (X → D)} {root : X}
    {Froot : FinitePartition (domains root) t}
    (edges : List (PartitionEdge domains)) (s : PartitionState domains t)
    (halign : s.Aligns R root Froot)
    (hsound : ∀ e ∈ edges, e.SoundOn (stabilizePartitions edges s).state R) :
    (stabilizePartitions edges s).state.Aligns R root Froot :=
  propagatePartitionState_aligns edges _ s halign hsound (.refl _)

end ImpDichotomy.CSP
