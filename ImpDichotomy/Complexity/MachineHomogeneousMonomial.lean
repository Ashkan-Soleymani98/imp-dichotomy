import ImpDichotomy.Complexity.MachineFiniteSupports
import ImpDichotomy.Complexity.MachineNatCount
import ImpDichotomy.Complexity.MachineFiniteAlphabetLookup
import ImpDichotomy.Reduction.Homogeneous.MonomialTables

/-! # Actual sorted scopes and fixed monomial-table names from factor words

Repeated variables are counted, rather than discarded. Only the sorted
distinct scope is deduplicated. The fixed degree bounds the dictionary of
positive exponent patterns; variable numbers remain binary stack data.
-/

namespace ImpDichotomy.Complexity.HomogeneousMonomialMachine

open Turing Computability MachineComposition Reduction.Homogeneous

def wordEncoding := FoldMachine.listEncoding finEncodingNatBool

def counts (factors : List ℕ) : List ℕ :=
  (FiniteSupportMachine.normalize factors).map (fun a => NatCountMachine.count (a,factors))

noncomputable def countsComputableInPolyTime : TM2ComputableInPolyTime wordEncoding wordEncoding counts := by
  have hargs:=fanoutComputableInPolyTime FoldMachine.ListSymbol.separator
    FiniteSupportMachine.normalizeComputableInPolyTime (idComputableInPolyTime wordEncoding)
  exact MachineComposition.comp hargs (encodedListMapWithContextComputableInPolyTime finEncodingNatBool finEncodingNatBool
    wordEncoding NatCountMachine.count NatCountMachine.computableInPolyTime)

def shapeWord {d : ℕ} (s : MonomialShape d) : List ℕ := List.ofFn s.exponent

theorem shapeWord_injective (d : ℕ) : Function.Injective (shapeWord (d := d)) := by
  intro s t h
  rcases s with ⟨⟨k,f⟩,hs⟩
  rcases t with ⟨⟨l,g⟩,ht⟩
  have hk : k=l:=Fin.ext (by simpa only [shapeWord,MonomialShape.exponent,MonomialShape.arity,List.length_ofFn] using congrArg List.length h)
  subst l
  apply Subtype.ext
  change (Sigma.mk k f : (j : Fin (d+1)) × (Fin j.val → Fin (d+1)))=Sigma.mk k g
  have hfg : f=g := by
    funext i
    apply Fin.ext
    have he:=congrArg (fun xs : List ℕ => xs[i.val]?) h
    simpa only [shapeWord,MonomialShape.exponent,MonomialShape.arity,List.getElem?_ofFn,dif_pos i.isLt,Option.some.injEq] using he
  cases hfg
  rfl

noncomputable def shapeTable (d : ℕ) : FiniteAlphabetLookupMachine.Table wordEncoding.Γ (MonomialShape d) := by
  classical
  exact (Finset.univ : Finset (MonomialShape d)).toList.map (fun s => (wordEncoding.encode (shapeWord s),s))

noncomputable def lookupShape (d : ℕ) (powers : List ℕ) : Option (MonomialShape d) := by
  classical
  exact FiniteAlphabetLookupMachine.lookup (shapeTable d) (wordEncoding.encode powers)

noncomputable def lookupShapeComputableInPolyTime (d : ℕ) :
    TM2ComputableInPolyTime wordEncoding (singletonEncoding (Option (MonomialShape d))) (lookupShape d) := by
  classical
  letI:=wordEncoding.ΓFin
  exact MachineComposition.comp (encodingWordComputableInPolyTime wordEncoding)
    (FiniteAlphabetLookupMachine.computableInPolyTime (shapeTable d))

theorem lookupShape_word {d : ℕ} (s : MonomialShape d) : lookupShape d (shapeWord s)=some s := by
  classical
  unfold lookupShape
  apply FiniteAlphabetLookupMachine.lookup_of_unique
  · exact List.mem_map.mpr ⟨s,by simp,rfl⟩
  · intro t ht
    obtain ⟨t',_,he⟩:=List.mem_map.mp ht
    have hword:=wordEncoding.toEncoding.encode_injective (congrArg Prod.fst he)
    have hs : t'=s:=shapeWord_injective d hword
    exact (congrArg Prod.snd he).symm.trans hs

theorem lookupShape_nil (d : ℕ) : lookupShape d []=none := by
  classical
  cases h : lookupShape d [] with
  | none => rfl
  | some s =>
    have hs:=FiniteAlphabetLookupMachine.lookup_sound (shapeTable d) (wordEncoding.encode []) s h
    obtain ⟨s',_,he⟩:=List.mem_map.mp hs
    have hword:=wordEncoding.toEncoding.encode_injective (congrArg Prod.fst he)
    have hlen:=congrArg List.length hword
    have hp:=s'.arity_pos
    simp only [shapeWord,List.length_ofFn,List.length_nil] at hlen
    omega

noncomputable def shape (d : ℕ) (factors : List ℕ) : Option (MonomialShape d) := lookupShape d (counts factors)

noncomputable def shapeComputableInPolyTime (d : ℕ) :
    TM2ComputableInPolyTime wordEncoding (singletonEncoding (Option (MonomialShape d))) (shape d) :=
  MachineComposition.comp countsComputableInPolyTime (lookupShapeComputableInPolyTime d)

noncomputable def outputEncoding (d : ℕ) := ProductMachine.encoding (singletonEncoding (Option (MonomialShape d))) wordEncoding

noncomputable def describe (d : ℕ) (factors : List ℕ) : Option (MonomialShape d) × List ℕ :=
  (shape d factors,FiniteSupportMachine.normalize factors)

noncomputable def computableInPolyTime (d : ℕ) : TM2ComputableInPolyTime wordEncoding (outputEncoding d) (describe d) :=
  fanoutComputableInPolyTime FoldMachine.ListSymbol.separator (shapeComputableInPolyTime d) FiniteSupportMachine.normalizeComputableInPolyTime

theorem shape_nil (d : ℕ) : shape d []=none := by
  rw [shape,counts]
  have hn : FiniteSupportMachine.normalize []=[]:=rfl
  rw [hn,List.map_nil,lookupShape_nil]

end ImpDichotomy.Complexity.HomogeneousMonomialMachine
