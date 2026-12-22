import ImpDichotomy.Complexity.MaintainedLinearFibreCorrectness
import ImpDichotomy.Complexity.LinearProbeCoordinateIdentities

/-! # Exact active coordinates of maintained anchor and basis probes -/

namespace ImpDichotomy.Complexity.MaintainedLinearChartMachine

open Algebra CSP LinearKernelWitnessCatalogue LinearEquationDictionary ActiveLinearCoordinateMachine

variable {D : Type} [Fintype D] [DecidableEq D] {m n : ℕ}

variable (w : (Fin m→D)→D) (hm : 2 ≤ m)
    (P : ScopedInstance (Fin n) D) (hclosed : ∀x,IsSubuniverse w (P.domains x : Set D))
    (hne : P.NonemptyDomains) (raw : ScopedInstanceMachine.Data (D := D))
    (hraw : ScopedInstanceMachine.Represents P raw)

local instance primeFact (q : primePalette w hm) : Fact q.val.Prime := ⟨primePalette_primes w hm q.property⟩

noncomputable def probeVector (charts : Data) (t : LinearAffineProbeMachine.Probe) : LinearSolutionImage.Space w hm raw :=
  LinearSolutionImage.coordinates w hm P hclosed hne raw hraw
    (LinearSolutionImage.fromValues w hm P hclosed hne (values w hm (t,(charts,raw))))

theorem probeVector_apply (charts : Data) (t : LinearAffineProbeMachine.Probe) (q : primePalette w hm)
    (i : Fin (columns w hm q.val raw).length) :
    probeVector w hm P hclosed hne raw hraw charts t q i=
      (value w hm q.val ((columns w hm q.val raw).get i,(t,(charts,raw))) : ZMod q.val) := by
  rw [probeVector,LinearSolutionImage.coordinates_fromValues,values_at_prime w hm q.val q.property]

noncomputable def anchor (charts : Data) : LinearSolutionImage.Space w hm raw := fun q=>
  LinearSolutionImage.wordVector q.val (columns w hm q.val raw).length (lookup (charts,q.val)).1

theorem probeVector_base (charts : Data) :
    probeVector w hm P hclosed hne raw hraw charts LinearAffineProbeMachine.base=anchor w hm raw charts := by
  funext q i
  rw [probeVector_apply]
  simp only [value,displacement,LinearAffineProbeMachine.displacement_base,Nat.cast_zero,add_zero,ZMod.natCast_zmod_val]
  rw [pointValue_get w hm q.val (charts,raw) (columns_nodup_represents w hm q.val P raw hraw) i]
  rfl

theorem probeVector_direction (charts : Data) (q : primePalette w hm) (word : List ℕ) :
    probeVector w hm P hclosed hne raw hraw charts (direction q.val word)=
      anchor w hm raw charts+Pi.single q (LinearSolutionImage.wordVector q.val (columns w hm q.val raw).length word) := by
  classical
  funext r i
  by_cases hr : r=q
  · subst r
    rw [Pi.add_apply,Pi.single_eq_same,Pi.add_apply,probeVector_apply]
    simp only [value,ZMod.natCast_zmod_val]
    have hd : displacement w hm q.val
        ((columns w hm q.val raw).get i,(direction q.val word,(charts,raw)))=(word[i.val]?).getD 0 :=
      LinearAffineProbeMachine.displacement_get w hm q.val raw
        (columns_nodup_represents w hm q.val P raw hraw) (0,word) i
    rw [hd,pointValue_get w hm q.val (charts,raw) (columns_nodup_represents w hm q.val P raw hraw) i]
    rfl
  · have hqr : q.val≠r.val := fun h=>hr (Subtype.ext h.symm)
    rw [Pi.add_apply,Pi.single_eq_of_ne hr,add_zero,probeVector_apply]
    have hd : displacement w hm r.val
        ((columns w hm r.val raw).get i,(direction q.val word,(charts,raw)))=0 :=
      LinearAffineProbeMachine.displacement_other w hm r.val q.val raw (0,word) _ hqr
    simp only [value,hd,Nat.cast_zero,add_zero,ZMod.natCast_zmod_val]
    rw [pointValue_get w hm r.val (charts,raw) (columns_nodup_represents w hm r.val P raw hraw) i]
    rfl

theorem mem_probes_iff (charts : Data) (t : LinearAffineProbeMachine.Probe) :
    t∈probes w hm charts ↔ t=LinearAffineProbeMachine.base ∨
      ∃q : primePalette w hm,∃word∈(lookup (charts,q.val)).2,t=direction q.val word := by
  classical
  rw [probes_eq,List.mem_cons]
  simp only [List.mem_flatMap,blockProbes,List.mem_map,Finset.mem_toList,Finset.mem_attach,true_and]
  constructor
  · rintro (h|⟨q,word,hw,h⟩)
    · exact Or.inl h
    · exact Or.inr ⟨q,word,hw,h.symm⟩
  · rintro (h|⟨q,word,hw,h⟩)
    · exact Or.inl h
    · exact Or.inr ⟨q,word,hw,h.symm⟩

end ImpDichotomy.Complexity.MaintainedLinearChartMachine
