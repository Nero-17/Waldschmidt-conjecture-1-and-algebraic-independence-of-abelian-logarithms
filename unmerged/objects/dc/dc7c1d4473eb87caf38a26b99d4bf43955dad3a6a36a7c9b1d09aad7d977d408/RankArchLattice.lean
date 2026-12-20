import Q484.HeightFull.MarkedArchClassical
import Q484.HeightFull.VectorArchPeriods
namespace Q484.HeightFull
open CategoryTheory AlgebraicGeometry Q484.Geometry Q484.AddSection Q484.AddChange
open Q484.Projection.ProjectiveChart Q484.Height
open scoped CategoryTheory.MonObj Classical
set_option maxHeartbeats 450000
variable {K : Type} [Field K] [NumberField K] [Algebra K ℂ] {A : AbelianVariety K}
    {E : VectorExtension A} {e : A.variety.left ⟶ space (Fin 3) K} [IsClosedImmersion e]
    {s : ∀ i, standardObject A e i ⟶ E.total} {c g₂ : K}
    (data : MarkedArchClassical E e s c g₂)

theorem rankArchLattice :
    Function.Injective data.Λ ∧ ∃ period : PeriodPair, ∀ z, data.S z = 0 ↔ z ∈ period.lattice := by
  have hi : LinearIndependent ℝ ![data.periods.a,data.periods.b] := by
    apply Fintype.linearIndependent_iff.mpr
    intro f hf i
    simp only [Fin.sum_univ_two,Matrix.cons_val_zero,Matrix.cons_val_one,Complex.real_smul] at hf
    have h := data.periods.independent (f 0) (f 1) hf
    fin_cases i
    · exact h.1
    · exact h.2
  constructor
  · intro k l h
    rw [data.eq,data.eq] at h
    exact vectorLatticeMap_injective _ _ hi h
  · refine ⟨⟨data.periods.a,data.periods.b,hi⟩,?_⟩
    intro z
    rw [data.hz,data.exactness,PeriodPair.mem_lattice]
    constructor
    · rintro ⟨⟨m,n⟩,h⟩
      exact ⟨m,n,(data.eq (m,n)).symm.trans h⟩
    · rintro ⟨m,n,h⟩
      exact ⟨(m,n),(data.eq (m,n)).trans h⟩

#print axioms rankArchLattice
end Q484.HeightFull
