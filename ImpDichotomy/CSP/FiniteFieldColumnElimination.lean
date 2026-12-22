import ImpDichotomy.Complexity.MachineFiniteFieldGaussian

/-! # Exact existential semantics of finite-field column elimination -/

namespace ImpDichotomy.CSP.FiniteFieldColumnElimination

open scoped BigOperators

variable {F : Type} [Field F] [Fintype F] [DecidableEq F] {n : ℕ}

abbrev Equation (F : Type) (n : ℕ) := F × (Fin n → F)

def Holds (r : Equation F n) (x : Fin n → F) : Prop := ∑ i,r.2 i*x i=r.1
def Satisfiable (rows : List (Equation F n)) : Prop := ∃ x : Fin n → F,∀ r∈rows,Holds r x

def drop (r : Equation F (n+1)) : Equation F n := (r.1,fun i => r.2 i.succ)

def eliminate (pivot r : Equation F (n+1)) : Equation F n :=
  (r.1-(r.2 0*(pivot.2 0)⁻¹)*pivot.1,
    fun i => r.2 i.succ-(r.2 0*(pivot.2 0)⁻¹)*pivot.2 i.succ)

theorem eliminate_sum (pivot r : Equation F (n+1)) (x : Fin n → F) :
    (∑ i,(eliminate pivot r).2 i*x i)=
      (∑ i,r.2 i.succ*x i)-(r.2 0*(pivot.2 0)⁻¹)*(∑ i,pivot.2 i.succ*x i) := by
  simp only [eliminate,sub_mul,Finset.sum_sub_distrib,←Finset.mul_sum,mul_assoc]

theorem holds_eliminate_of_holds (pivot r : Equation F (n+1)) (x : Fin (n+1) → F)
    (hp0 : pivot.2 0≠0) (hp : Holds pivot x) (hr : Holds r x) : Holds (eliminate pivot r) (fun i => x i.succ) := by
  rw [Holds,Fin.sum_univ_succ] at hp hr
  rw [Holds,eliminate_sum]
  change _=r.1-(r.2 0*(pivot.2 0)⁻¹)*pivot.1
  have hcancel : (pivot.2 0)⁻¹*pivot.2 0=1 := inv_mul_cancel₀ hp0
  linear_combination hr-(r.2 0*(pivot.2 0)⁻¹)*hp+(r.2 0*x 0)*hcancel

theorem holds_eliminate_iff (pivot r : Equation F (n+1)) (x : Fin n → F) :
    Holds (eliminate pivot r) x ↔
      Holds r (Fin.cons ((pivot.2 0)⁻¹*(pivot.1-∑ i,pivot.2 i.succ*x i)) x) := by
  rw [Holds,eliminate_sum,Holds,Fin.sum_univ_succ]
  simp only [Fin.cons_zero,Fin.cons_succ,eliminate]
  constructor <;> intro h <;> linear_combination h

theorem satisfiable_eliminate_iff (rows : List (Equation F (n+1))) (pivot : Equation F (n+1))
    (hp : pivot∈rows) (hp0 : pivot.2 0≠0) : Satisfiable (rows.map (eliminate pivot)) ↔ Satisfiable rows := by
  constructor
  · rintro ⟨x,hx⟩
    refine ⟨Fin.cons ((pivot.2 0)⁻¹*(pivot.1-∑ i,pivot.2 i.succ*x i)) x,?_⟩
    intro r hr
    exact (holds_eliminate_iff pivot r x).mp (hx _ (List.mem_map.mpr ⟨r,hr,rfl⟩))
  · rintro ⟨x,hx⟩
    refine ⟨fun i => x i.succ,?_⟩
    intro r hr
    obtain ⟨source,hsource,rfl⟩:=List.mem_map.mp hr
    exact holds_eliminate_of_holds pivot source x hp0 (hx pivot hp) (hx source hsource)

theorem satisfiable_drop_iff (rows : List (Equation F (n+1)))
    (hz : ∀ r∈rows,r.2 0=0) : Satisfiable (rows.map drop) ↔ Satisfiable rows := by
  constructor
  · rintro ⟨x,hx⟩
    refine ⟨Fin.cons 0 x,?_⟩
    intro r hr
    have h:=hx _ (List.mem_map.mpr ⟨r,hr,rfl⟩)
    simpa only [Holds,Fin.sum_univ_succ,Fin.cons_zero,Fin.cons_succ,mul_zero,zero_add,drop] using h
  · rintro ⟨x,hx⟩
    refine ⟨fun i => x i.succ,?_⟩
    intro r hr
    obtain ⟨source,hsource,rfl⟩:=List.mem_map.mp hr
    have h:=hx source hsource
    simpa only [Holds,Fin.sum_univ_succ,hz source hsource,zero_mul,zero_add,drop] using h

end ImpDichotomy.CSP.FiniteFieldColumnElimination
