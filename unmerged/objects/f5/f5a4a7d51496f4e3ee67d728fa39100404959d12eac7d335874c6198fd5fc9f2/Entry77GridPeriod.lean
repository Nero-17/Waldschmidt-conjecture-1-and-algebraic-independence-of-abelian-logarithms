import Q484.JointCrystal.Entry75LegendreGlobal
import Q484.SingleCrystal.ChainSelectDlmf
import Q484.HeightComplex.FactorModeBasis
namespace Q484.Katz
open NumberField CategoryTheory AlgebraicGeometry Q484.Geometry Q484.AddSection Q484.AddGraph
open Q484.Local Q484.AddChange Q484.Projection.ProjectiveChart Q484.Height.MarkedProjection
open Q484.Height Q484.HeightGrid Q484.HeightFull Q484.HeightFull.MarkedArchClassical
open Q484.Height.ComplexFactor Q484.JointCrystal Matrix
open scoped CategoryTheory.MonObj Classical
variable {L : Type} [Field L] [NumberField L] {A : AbelianVariety L}
    {E : VectorExtension A} {e : A.variety.left ⟶ space (Fin 3) L} [IsClosedImmersion e]
    {s : ∀ i, standardObject A e i ⟶ E.total} [Algebra L ℂ] {c g₂ : L}
set_option maxHeartbeats 1800000

theorem entry77GridPeriod (data : MarkedArchClassical E e s c g₂)
    (orient : 0 < (data.periods.a / data.periods.b).im)
    (wp : data.X = FW.wp data.periods)
    (hz : ∀ z, data.S z ≠ 0 → HasDerivAt data.ζ (-data.X z) z) :
    let Ω := twistPeriods data.Λ data.quasi
    let U := Ω.adjugate
    Ω.det = modeTau ∧ U.det = modeTau ∧
    data.Λ (1,0) = 2 * Real.pi * Complex.I * U⁻¹ 0 0 ∧
    data.Λ (0,1) = 2 * Real.pi * Complex.I * U⁻¹ 0 1 ∧
    data.quasi (1,0) = 2 * Real.pi * Complex.I * U⁻¹ 1 0 ∧
    data.quasi (0,1) = 2 * Real.pi * Complex.I * U⁻¹ 1 1 ∧
    (∀ r : Fin 2, 2 * Real.pi * Complex.I * U⁻¹ 0 r =
      data.Λ (if r = 0 then (1,0) else (0,1))) ∧
    (∀ r : Fin 2, 2 * Real.pi * Complex.I * U⁻¹ 1 r =
      data.quasi (if r = 0 then (1,0) else (0,1))) := by
  intro Ω U
  have hΩ : Ω.det = modeTau := data.chartOmega entry75LegendreGlobal
    (classicalZetaDerivative_of_dlmf chainSelectDlmf) hz (fun z _ => congrFun wp z) orient
  have hU : U.det = modeTau := by simp [U,Matrix.det_adjugate,hΩ]
  have eq : Ω = modeTau • U⁻¹ := by
    have hi : IsUnit U.det := isUnit_iff_ne_zero.mpr (hU.symm ▸ tau_ne)
    calc
      Ω = Ω * (U * U⁻¹) := by rw [Matrix.mul_nonsing_inv _ hi,mul_one]
      _ = _ := by rw [← Matrix.mul_assoc,show Ω * U = _ from Matrix.mul_adjugate Ω,hΩ,
        Matrix.smul_mul,one_mul]
  have cell (i j : Fin 2) : Ω i j = 2 * Real.pi * Complex.I * U⁻¹ i j :=
    congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ => M i j) eq
  refine ⟨hΩ,hU,cell 0 0,cell 0 1,cell 1 0,cell 1 1,?_,?_⟩
  · intro r
    rw [← cell]
    fin_cases r <;> rfl
  · intro r
    rw [← cell]
    fin_cases r <;> rfl
#print axioms entry77GridPeriod
end Q484.Katz
