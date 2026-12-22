import ImpDichotomy.Complexity.MachineQuotientPointValues
import ImpDichotomy.Complexity.MachineFiniteAlphabetLookup

/-! # A finite word dictionary for the literal linear-witness inverse

The key records a current-domain symbol and a fixed rectangular list of
prime-coordinate residues. The dictionary contains exactly the genuine
kernel classes of every nonempty closed current subset.
-/

namespace ImpDichotomy.Complexity.QuotientPointDictionary

open Turing Computability MachineComposition Algebra LinearKernelWitnessCatalogue LinearEquationDictionary

variable {D : Type} [Fintype D] [DecidableEq D] {m : ℕ}

abbrev Index (w : (Fin m → D) → D) (hm : 2 ≤ m) := primePalette w hm × Fin (blockWidth w hm)

noncomputable def indices (w : (Fin m → D) → D) (hm : 2 ≤ m) : List (Index w hm) := Finset.univ.toList

theorem mem_indices (w : (Fin m → D) → D) (hm : 2 ≤ m) (i : Index w hm) : i∈indices w hm := by
  classical
  simp [indices]

theorem witness_prime_mem (w : (Fin m → D) → D) (hm : 2 ≤ m) (S : GoodSubset w)
    (j : Fin (witness w hm S).dimension) : (witness w hm S).prime j∈primePalette w hm := by
  classical
  apply Finset.mem_insert_of_mem
  exact Finset.mem_biUnion.mpr ⟨S,Finset.mem_univ _,Finset.mem_image.mpr ⟨j,Finset.mem_univ _,rfl⟩⟩

noncomputable def expected (w : (Fin m → D) → D) (hm : 2 ≤ m) (S : GoodSubset w)
    (a : LinearKernelCodeMachine.quotientDomain w S.val) (i : Index w hm) : ℕ := by
  classical
  exact if hj : i.2.val<(witness w hm S).dimension then
    if (witness w hm S).prime ⟨i.2.val,hj⟩=i.1.val then ((witness w hm S).equiv a ⟨i.2.val,hj⟩).val else 0
    else 0

noncomputable def expectedList (w : (Fin m → D) → D) (hm : 2 ≤ m) (S : GoodSubset w)
    (a : LinearKernelCodeMachine.quotientDomain w S.val) : List ℕ := (indices w hm).map (expected w hm S a)

theorem expected_own (w : (Fin m → D) → D) (hm : 2 ≤ m) (S : GoodSubset w)
    (a : LinearKernelCodeMachine.quotientDomain w S.val) (j : Fin (witness w hm S).dimension) :
    expected w hm S a (⟨(witness w hm S).prime j,witness_prime_mem w hm S j⟩,
      ⟨j.val,j.isLt.trans_le (dimension_le_blockWidth w hm S)⟩)=((witness w hm S).equiv a j).val := by
  classical
  simp only [expected,dif_pos j.isLt,ite_true]

theorem expectedList_injective (w : (Fin m → D) → D) (hm : 2 ≤ m) (S : GoodSubset w) :
    Function.Injective (expectedList w hm S) := by
  intro a b hab
  apply (witness w hm S).equiv.injective
  funext j
  letI : NeZero ((witness w hm S).prime j) := ⟨(witness w hm S).isPrime j |>.ne_zero⟩
  apply ZMod.val_injective
  have h:=(List.map_inj_left.mp hab)
    (⟨(witness w hm S).prime j,witness_prime_mem w hm S j⟩,
      ⟨j.val,j.isLt.trans_le (dimension_le_blockWidth w hm S)⟩) (mem_indices w hm _)
  simpa only [expected_own] using h

def keyEncoding : FinEncoding (Finset D × List ℕ) :=
  ProductMachine.encoding (DomainTableMachine.elementEncoding (D := D)) UnboundedParserMachine.natListEncoding

abbrev Entry (w : (Fin m → D) → D) := (S : GoodSubset w) × LinearKernelCodeMachine.quotientDomain w S.val

noncomputable def table (w : (Fin m → D) → D) (hm : 2 ≤ m) :
    FiniteAlphabetLookupMachine.Table (keyEncoding (D := D)).Γ (Finset D) := by
  classical
  exact (Finset.univ : Finset (Entry w)).toList.map
    (fun e => ((keyEncoding (D := D)).encode (e.1.val,expectedList w hm e.1 e.2),e.2.val))

noncomputable def decode (w : (Fin m → D) → D) (hm : 2 ≤ m) (key : Finset D × List ℕ) : Finset D := by
  classical
  exact (FiniteAlphabetLookupMachine.lookup (table w hm) ((keyEncoding (D := D)).encode key)).getD ∅

noncomputable def computableInPolyTime (w : (Fin m → D) → D) (hm : 2 ≤ m) :
    TM2ComputableInPolyTime (keyEncoding (D := D)) (singletonEncoding (Finset D)) (decode w hm) := by
  classical
  letI := (keyEncoding (D := D)).ΓFin
  have h:=MachineComposition.comp (encodingWordComputableInPolyTime (keyEncoding (D := D)))
    (FiniteAlphabetLookupMachine.computableInPolyTime (table w hm))
  exact MachineComposition.comp h (finiteInputFunctionComputableInPolyTime (singletonEncoding (Finset D)) (∅ : Finset D)
    (fun a : Option (Finset D) => a.getD ∅))

theorem decode_expected (w : (Fin m → D) → D) (hm : 2 ≤ m) (S : GoodSubset w)
    (a : LinearKernelCodeMachine.quotientDomain w S.val) : decode w hm (S.val,expectedList w hm S a)=a.val := by
  classical
  unfold decode
  rw [show FiniteAlphabetLookupMachine.lookup (table w hm)
      ((keyEncoding (D := D)).encode (S.val,expectedList w hm S a))=some a.val from ?_]
  · rfl
  apply FiniteAlphabetLookupMachine.lookup_of_unique
  · exact List.mem_map.mpr ⟨⟨S,a⟩,by simp,rfl⟩
  · intro b hb
    obtain ⟨⟨S',a'⟩,_,he⟩:=List.mem_map.mp hb
    have hkey:=(keyEncoding (D := D)).toEncoding.encode_injective (congrArg Prod.fst he)
    have hS : S'=S := Subtype.ext (congrArg Prod.fst hkey)
    subst S'
    have ha : a'=a := expectedList_injective w hm S (congrArg Prod.snd hkey)
    subst a'
    exact (congrArg Prod.snd he).symm

theorem decode_empty (w : (Fin m → D) → D) (hm : 2 ≤ m) (digits : List ℕ) :
    decode w hm ((∅ : Finset D),digits)=∅ := by
  classical
  unfold decode
  cases hl : FiniteAlphabetLookupMachine.lookup (table w hm) ((keyEncoding (D := D)).encode (∅,digits)) with
  | none => rfl
  | some b =>
    have hb:=FiniteAlphabetLookupMachine.lookup_sound _ _ _ hl
    obtain ⟨⟨S,a⟩,_,he⟩:=List.mem_map.mp hb
    have hkey:=(keyEncoding (D := D)).toEncoding.encode_injective (congrArg Prod.fst he)
    have hS : S.val=∅:=congrArg Prod.fst hkey
    exact False.elim (by simpa only [hS,Finset.not_nonempty_empty] using S.property.2)

end ImpDichotomy.Complexity.QuotientPointDictionary
