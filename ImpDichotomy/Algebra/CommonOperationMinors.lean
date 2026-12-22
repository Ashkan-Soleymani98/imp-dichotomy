import ImpDichotomy.Algebra.LanguageClones

/-!
# One actual clone operation containing a finite family as minors

Disjoint block composition of two idempotent operations has both of them
as identification minors. Finite iteration therefore represents every
operation of a fixed arity in a finite idempotent clone by one operation.
The witness retains its actual positive arity and every minor map.
-/

namespace ImpDichotomy.Algebra

variable {D : Type} {m n q : ℕ}

def OperationMinor (f : (Fin m → D) → D) (t : (Fin n → D) → D) : Prop :=
  ∃ position : Fin n → Fin m, ∀ a, t (fun i => a (position i)) = f a

theorem OperationMinor.refl (f : (Fin m → D) → D) : OperationMinor f f :=
  ⟨id, fun _ => rfl⟩

theorem OperationMinor.trans {f : (Fin m → D) → D} {g : (Fin n → D) → D}
    {t : (Fin q → D) → D} (hfg : OperationMinor f g) (hgt : OperationMinor g t) :
    OperationMinor f t := by
  obtain ⟨p, hp⟩ := hfg
  obtain ⟨s, hs⟩ := hgt
  refine ⟨p ∘ s, ?_⟩
  intro a
  exact (hs (fun i => a (p i))).trans (hp a)

def blockComposite (f : (Fin m → D) → D) (g : (Fin n → D) → D) :
    (Fin (m * n) → D) → D :=
  fun a => f (fun i => g (fun j => a (finProdFinEquiv (i, j))))

theorem blockComposite_idempotent {f : (Fin m → D) → D} {g : (Fin n → D) → D}
    (hf : IsIdempotent f) (hg : IsIdempotent g) : IsIdempotent (blockComposite f g) := by
  intro d
  change f (fun _ => g (fun _ => d)) = d
  rw [hg d, hf d]

theorem blockComposite_outer_minor (f : (Fin m → D) → D) {g : (Fin n → D) → D}
    (hg : IsIdempotent g) : OperationMinor f (blockComposite f g) := by
  refine ⟨fun i => (finProdFinEquiv.symm i).1, ?_⟩
  intro a
  change f (fun i => g (fun j => a ((finProdFinEquiv.symm (finProdFinEquiv (i, j))).1))) = f a
  simp only [Equiv.symm_apply_apply]
  exact congrArg f (funext (fun i => hg (a i)))

theorem blockComposite_inner_minor {f : (Fin m → D) → D} (hf : IsIdempotent f)
    (g : (Fin n → D) → D) : OperationMinor g (blockComposite f g) := by
  refine ⟨fun i => (finProdFinEquiv.symm i).2, ?_⟩
  intro a
  change f (fun i => g (fun j => a ((finProdFinEquiv.symm (finProdFinEquiv (i, j))).2))) = g a
  simpa only [Equiv.symm_apply_apply] using hf (g a)

namespace OperationClone

theorem minor_mem (C : OperationClone D) {f : (Fin m → D) → D}
    {t : (Fin n → D) → D} (ht : t ∈ C.operations n) (hf : OperationMinor f t) :
    f ∈ C.operations m := by
  obtain ⟨p, hp⟩ := hf
  have h := C.composition n m t (fun i a => a (p i)) ht (fun i => C.projections m (p i))
  exact (funext hp) ▸ h

theorem blockComposite_mem (C : OperationClone D) {f : (Fin m → D) → D}
    {g : (Fin n → D) → D} (hf : f ∈ C.operations m) (hg : g ∈ C.operations n) :
    blockComposite f g ∈ C.operations (m * n) :=
  C.composition m (m * n) f (fun i a => g (fun j => a (finProdFinEquiv (i, j)))) hf
    (fun i => C.composition n (m * n) g
      (fun j a => a (finProdFinEquiv (i, j))) hg
      (fun j => C.projections (m * n) (finProdFinEquiv (i, j))))

theorem exists_common_minor_list (C : OperationClone D) (hm : 0 < m)
    (operations : List ((Fin m → D) → D))
    (hmem : ∀ f ∈ operations, f ∈ C.operations m)
    (hid : ∀ f ∈ operations, IsIdempotent f) :
    ∃ n, 0 < n ∧ ∃ t : (Fin n → D) → D,
      t ∈ C.operations n ∧ IsIdempotent t ∧ ∀ f ∈ operations, OperationMinor f t := by
  induction operations with
  | nil =>
    exact ⟨1, by omega, projectionOperation 0, C.projections 1 0,
      isIdempotent_projection 0, by simp⟩
  | cons f operations ih =>
    obtain ⟨n, hn, t, ht, htid, hminor⟩ := ih
      (fun g hg => hmem g (List.mem_cons_of_mem _ hg))
      (fun g hg => hid g (List.mem_cons_of_mem _ hg))
    have hf := hmem f List.mem_cons_self
    have hfid := hid f List.mem_cons_self
    refine ⟨m * n, Nat.mul_pos hm hn, blockComposite f t, C.blockComposite_mem hf ht,
      blockComposite_idempotent hfid htid, ?_⟩
    intro g hg
    rcases List.mem_cons.mp hg with rfl | hg
    · exact blockComposite_outer_minor _ htid
    · exact (hminor g hg).trans (blockComposite_inner_minor hfid t)

theorem exists_common_minor_arity [Fintype D] (C : OperationClone D) (hm : 0 < m)
    (hid : ∀ f ∈ C.operations m, IsIdempotent f) :
    ∃ n, 0 < n ∧ ∃ t : (Fin n → D) → D,
      t ∈ C.operations n ∧ IsIdempotent t ∧ ∀ f ∈ C.operations m, OperationMinor f t := by
  classical
  let fs : Finset ((Fin m → D) → D) := Finset.univ.filter (fun f => f ∈ C.operations m)
  obtain ⟨n, hn, t, ht, htid, hminor⟩ := C.exists_common_minor_list hm fs.toList
    (by intro f hf; exact (Finset.mem_filter.mp (Finset.mem_toList.mp hf)).2)
    (by intro f hf; exact hid f (Finset.mem_filter.mp (Finset.mem_toList.mp hf)).2)
  refine ⟨n, hn, t, ht, htid, ?_⟩
  intro f hf
  exact hminor f (Finset.mem_toList.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hf⟩))

end OperationClone

end ImpDichotomy.Algebra
