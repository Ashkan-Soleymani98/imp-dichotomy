import ImpDichotomy.Complexity.HomogeneousMetadataBounds
import Mathlib.Logic.Equiv.Fin.Basic

/-! # Disjoint finite roles and valuations for the literal forward numbering

This is a mathematical witness-packing lemma, not a runtime assumption.
Every role is injected into exactly the binary names emitted by the writer.
-/

namespace ImpDichotomy.Complexity.HomogeneousForwardLayout

open HomogeneousMetadataMachine

abbrev Role (raw : BinaryInput.Unbounded.InputData) :=
  Fin 2 ⊕ (Fin raw.1.length ⊕ (Fin raw.2.2.length ⊕
    (Fin (gateCount raw) ⊕ (Fin (gateCount raw) × Fin (metadata raw).2.2.2))))

def roleEquiv (raw : BinaryInput.Unbounded.InputData) : Role raw ≃
    Fin (2+(raw.1.length+(raw.2.2.length+(gateCount raw+gateCount raw*(metadata raw).2.2.2)))) := by
  let ea:=finProdFinEquiv (m := gateCount raw) (n := (metadata raw).2.2.2)
  let eg:=(Equiv.sumCongr (Equiv.refl (Fin (gateCount raw))) ea).trans finSumFinEquiv
  let em:=(Equiv.sumCongr (Equiv.refl (Fin raw.2.2.length)) eg).trans finSumFinEquiv
  let eb:=(Equiv.sumCongr (Equiv.refl (Fin raw.1.length)) em).trans finSumFinEquiv
  exact (Equiv.sumCongr (Equiv.refl (Fin 2)) eb).trans finSumFinEquiv

def number (raw : BinaryInput.Unbounded.InputData) (r : Role raw) : ℕ := (roleEquiv raw r).val

theorem number_injective (raw : BinaryInput.Unbounded.InputData) : Function.Injective (number raw) :=
  Fin.val_injective.comp (roleEquiv raw).injective

theorem number_scale (raw : BinaryInput.Unbounded.InputData) (i : Fin 2) : number raw (.inl i)=i.val := rfl

theorem number_base (raw : BinaryInput.Unbounded.InputData) (i : Fin raw.1.length) :
    number raw (.inr (.inl i))=2+i.val := rfl

theorem number_monomial (raw : BinaryInput.Unbounded.InputData) (i : Fin raw.2.2.length) :
    number raw (.inr (.inr (.inl i)))=(metadata raw).1+i.val := by
  change 2+(raw.1.length+i.val)=_
  simp only [metadata]
  omega

theorem number_gate (raw : BinaryInput.Unbounded.InputData) (j : Fin (gateCount raw)) :
    number raw (.inr (.inr (.inr (.inl j))))=(metadata raw).2.1+j.val := by
  change 2+(raw.1.length+(raw.2.2.length+j.val))=_
  simp only [metadata]
  omega

theorem number_aux (raw : BinaryInput.Unbounded.InputData) (j : Fin (gateCount raw)) (k : Fin (metadata raw).2.2.2) :
    number raw (.inr (.inr (.inr (.inr (j,k)))))=(metadata raw).2.2.1+j.val*(metadata raw).2.2.2+k.val := by
  change 2 + (raw.1.length + (raw.2.2.length + (gateCount raw + (k.val + (metadata raw).2.2.2 * j.val)))) = _
  rw [Nat.mul_comm (metadata raw).2.2.2 j.val]
  simp only [metadata,gateCount]
  omega

theorem number_lt_total (raw : BinaryInput.Unbounded.InputData) (r : Role raw) : number raw r<total raw := by
  have h:=(roleEquiv raw r).isLt
  rw [total_eq]
  change (roleEquiv raw r).val<_
  simp only [metadata,gateCount] at h ⊢
  omega

structure Values (raw : BinaryInput.Unbounded.InputData) where
  scale : ℚ
  base : Fin raw.1.length → ℚ
  monomial : Fin raw.2.2.length → ℚ
  gates : Fin (gateCount raw) → ℚ
  auxiliary : Fin (gateCount raw) → Fin (metadata raw).2.2.2 → ℚ

def Values.atRole {raw : BinaryInput.Unbounded.InputData} (v : Values raw) : Role raw → ℚ
  | .inl i => if i=0 then 0 else v.scale
  | .inr (.inl i) => v.base i
  | .inr (.inr (.inl i)) => v.monomial i
  | .inr (.inr (.inr (.inl i))) => v.gates i
  | .inr (.inr (.inr (.inr (j,k)))) => v.auxiliary j k

noncomputable def Values.pack {raw : BinaryInput.Unbounded.InputData} (v : Values raw) : ℕ → ℚ :=
  Function.extend (number raw) v.atRole (fun _ => 0)

theorem Values.pack_number {raw : BinaryInput.Unbounded.InputData} (v : Values raw) (r : Role raw) :
    v.pack (number raw r)=v.atRole r := (number_injective raw).extend_apply v.atRole (fun _ => 0) r

theorem Values.pack_zero {raw : BinaryInput.Unbounded.InputData} (v : Values raw) : v.pack 0=0 := by
  simpa only [number_scale,Values.atRole,ite_true] using v.pack_number (.inl 0)

theorem Values.pack_scale {raw : BinaryInput.Unbounded.InputData} (v : Values raw) : v.pack 1=v.scale := by
  simpa only [number_scale,Values.atRole,show (1 : Fin 2)≠0 by decide,if_false] using v.pack_number (.inl 1)

theorem Values.pack_base {raw : BinaryInput.Unbounded.InputData} (v : Values raw) (i : Fin raw.1.length) :
    v.pack (2+i.val)=v.base i := by simpa only [number_base,Values.atRole] using v.pack_number (.inr (.inl i))

theorem Values.pack_monomial {raw : BinaryInput.Unbounded.InputData} (v : Values raw) (i : Fin raw.2.2.length) :
    v.pack ((metadata raw).1+i.val)=v.monomial i := by simpa only [number_monomial,Values.atRole] using v.pack_number (.inr (.inr (.inl i)))

theorem Values.pack_gate {raw : BinaryInput.Unbounded.InputData} (v : Values raw) (j : Fin (gateCount raw)) :
    v.pack ((metadata raw).2.1+j.val)=v.gates j := by simpa only [number_gate,Values.atRole] using v.pack_number (.inr (.inr (.inr (.inl j))))

theorem Values.pack_aux {raw : BinaryInput.Unbounded.InputData} (v : Values raw) (j : Fin (gateCount raw)) (k : Fin (metadata raw).2.2.2) :
    v.pack ((metadata raw).2.2.1+j.val*(metadata raw).2.2.2+k.val)=v.auxiliary j k := by
  simpa only [number_aux,Values.atRole] using v.pack_number (.inr (.inr (.inr (.inr (j,k)))))

end ImpDichotomy.Complexity.HomogeneousForwardLayout
