import ImpDichotomy.Complexity.LinearSolutionCoordinates
import ImpDichotomy.Complexity.MachineFiniteAlphabetLookup

/-!
# Fixed dictionaries for partial least-linear-quotient coordinate pins

A key contains the original current subset, an original value, a prime,
a local witness coordinate and a residue. The table contains precisely
the genuine coordinate values of the fixed kernel-code witnesses. All
unbounded integers remain input words; finite control stores only a fixed
finite dictionary over the fixed algebra.
-/

namespace ImpDichotomy.Complexity.PartialCoordinatePinDictionary

open Turing Computability MachineComposition Algebra LinearKernelWitnessCatalogue

variable {D : Type} [Fintype D] [DecidableEq D] {m : ℕ}

abbrev CoordinateKey := ℕ × (ℕ × ℕ)
abbrev Key (D : Type) := Finset D × (D × CoordinateKey)

def coordinateEncoding := ProductMachine.encoding finEncodingNatBool
  (ProductMachine.encoding finEncodingNatBool finEncodingNatBool)

def keyEncoding : FinEncoding (Key D) :=
  ProductMachine.encoding (DomainTableMachine.elementEncoding (D := D))
    (ProductMachine.encoding (singletonEncoding D) coordinateEncoding)

abbrev Entry (w : (Fin m → D) → D) (hm : 2 ≤ m) :=
  (S : GoodSubset w)  ×  (({a : D // a ∈ S.val}) × Fin (witness w hm S).dimension)

noncomputable instance (w : (Fin m → D) → D) (hm : 2 ≤ m) : Fintype (Entry w hm) := Fintype.ofFinite _

noncomputable def codeValue (w : (Fin m → D) → D) (S : GoodSubset w) (a : (S.val : Set D)) :
    LinearKernelCodeMachine.quotientDomain w S.val :=
  ⟨LinearKernelCodeMachine.block w S.val a.val,
    LinearKernelCodeMachine.block_mem w S.val S.property.1 a⟩

noncomputable def entryKey (w : (Fin m → D) → D) (hm : 2 ≤ m) (e : Entry w hm) : Key D :=
  (e.1.val,(e.2.1.val,((witness w hm e.1).prime e.2.2,
    (e.2.2.val,((witness w hm e.1).equiv (codeValue w e.1 e.2.1) e.2.2).val))))

noncomputable def table (w : (Fin m → D) → D) (hm : 2 ≤ m) :
    FiniteAlphabetLookupMachine.Table (keyEncoding (D := D)).Γ Bool := by
  classical
  exact (Finset.univ : Finset (Entry w hm)).toList.map
    (fun e => ((keyEncoding (D := D)).encode (entryKey w hm e),true))

noncomputable def accepts (w : (Fin m → D) → D) (hm : 2 ≤ m) (key : Key D) : Bool :=
  by
  classical
  exact (FiniteAlphabetLookupMachine.lookup (table w hm) ((keyEncoding (D := D)).encode key)).getD false

noncomputable def computableInPolyTime (w : (Fin m → D) → D) (hm : 2 ≤ m) :
    TM2ComputableInPolyTime (keyEncoding (D := D)) finEncodingBoolBool (accepts w hm) := by
  classical
  letI := (keyEncoding (D := D)).ΓFin
  have h := MachineComposition.comp (encodingWordComputableInPolyTime (keyEncoding (D := D)))
    (FiniteAlphabetLookupMachine.computableInPolyTime (table w hm))
  exact MachineComposition.comp h
    (finiteInputFunctionComputableInPolyTime finEncodingBoolBool false
      (fun value : Option Bool => value.getD false))

theorem accepts_iff_entry (w : (Fin m → D) → D) (hm : 2 ≤ m) (key : Key D) :
    accepts w hm key=true ↔ ∃ e : Entry w hm,entryKey w hm e=key := by
  classical
  constructor
  · intro htrue
    cases hl : FiniteAlphabetLookupMachine.lookup (table w hm) ((keyEncoding (D := D)).encode key) with
    | none => simp only [accepts,hl,Option.getD_none,Bool.false_eq_true] at htrue
    | some value =>
      cases value with
      | false => simp only [accepts,hl,Option.getD_some,Bool.false_eq_true] at htrue
      | true =>
        have hmem := FiniteAlphabetLookupMachine.lookup_sound _ _ _ hl
        obtain ⟨e,_,heq⟩ := List.mem_map.mp hmem
        exact ⟨e,(keyEncoding (D := D)).toEncoding.encode_injective (congrArg Prod.fst heq)⟩
  · rintro ⟨e,heq⟩
    have hmem : ((keyEncoding (D := D)).encode key,true)∈table w hm := by
      apply List.mem_map.mpr
      refine ⟨e,by simp,?_⟩
      rw [heq]
    have hunique : ∀ value,((keyEncoding (D := D)).encode key,value)∈table w hm  →  value=true := by
      intro value hvalue
      obtain ⟨e,_,heq⟩ := List.mem_map.mp hvalue
      exact (congrArg Prod.snd heq).symm
    rw [accepts,FiniteAlphabetLookupMachine.lookup_of_unique _ _ true hmem hunique]
    rfl

theorem accepts_own (w : (Fin m → D) → D) (hm : 2 ≤ m) (S : GoodSubset w)
    (a : (S.val : Set D)) (j : Fin (witness w hm S).dimension) (residue : ℕ) :
    accepts w hm (S.val,(a.val,((witness w hm S).prime j,(j.val,residue))))=true ↔
      residue=((witness w hm S).equiv (codeValue w S a) j).val := by
  rw [accepts_iff_entry]
  constructor
  · rintro ⟨⟨S',a',j'⟩,heq⟩
    have hS : S'=S := Subtype.ext (congrArg Prod.fst heq)
    subst S'
    have ha : a'=a := Subtype.ext (congrArg (fun key : Key D => key.2.1) heq)
    subst a'
    have hj : j'=j := Fin.ext (congrArg (fun key : Key D => key.2.2.2.1) heq)
    subst j'
    exact (congrArg (fun key : Key D => key.2.2.2.2) heq).symm
  · intro hresidue
    exact ⟨⟨S,a,j⟩,by rw [hresidue]; rfl⟩

theorem accepts_own_value (w : (Fin m → D) → D) (hm : 2 ≤ m) (S : GoodSubset w)
    (a : (S.val : Set D)) (j : Fin (witness w hm S).dimension)
    (value : ZMod ((witness w hm S).prime j)) :
    accepts w hm (S.val,(a.val,((witness w hm S).prime j,(j.val,value.val))))=true ↔
      (witness w hm S).equiv (codeValue w S a) j=value := by
  letI : NeZero ((witness w hm S).prime j) := ⟨((witness w hm S).isPrime j).ne_zero⟩
  rw [accepts_own]
  exact ⟨fun h => (ZMod.val_injective _) h.symm,fun h => congrArg ZMod.val h.symm⟩

end ImpDichotomy.Complexity.PartialCoordinatePinDictionary
