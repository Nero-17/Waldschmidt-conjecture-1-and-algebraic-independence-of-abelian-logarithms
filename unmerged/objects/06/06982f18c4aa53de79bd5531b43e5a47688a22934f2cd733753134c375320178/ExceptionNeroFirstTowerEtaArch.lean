import Q484.Crystal.ExceptionNeroFirstTowerEta
import Q484.HeightFull.VectorArchWp
open scoped PeriodPair

namespace Q484.Crystal.NeroFirstCopy
open CategoryTheory AlgebraicGeometry Q484.Geometry Q484.AddSection Q484.AddGraph
open Q484.Local Q484.AddChange Q484.Projection.ProjectiveChart Q484.Height.MarkedProjection
open Q484.Height Q484.HeightGrid Q484.HeightFull Q484.JointCrystal Q484.MixedSlots
open scoped CategoryTheory.MonObj Classical
attribute [local instance] sectionAlgebra
set_option maxHeartbeats 2000000
set_option synthInstance.maxSize 8192

variable {L : Type} [Field L] [NumberField L] {A : AbelianVariety L}
    {E : VectorExtension A} {e : A.variety.left ⟶ space (Fin 3) L} [IsClosedImmersion e]
    {s : ∀ i, standardObject A e i ⟶ E.total} [Algebra L ℂ] {c g₂ : L}

theorem firstTowerEtaArch (data : MarkedArchClassical E e s c g₂)
    {K F : Type} [Field K] [Field F] [Algebra K F] [DecidableEq F] [Algebra F ℂ]
    {W : Fin 3 → WeierstrassCurve.Affine K} (d : ∀ i, CurveBetti (W i) F)
    (hi : ∀ i, LinearIndependent ℝ ![(d i).Λ (1,0),(d i).Λ (0,1)]) (i : Fin 3)
    (hl : data.Λ = (d i).Λ)
    {P : Prop}
    (arch : data.X = FW.wp data.periods ∧
      (∀ z, data.S z ≠ 0 → HasDerivAt data.ζ (-data.X z) z) ∧ P) :
    ∃ q : ℤ × ℤ →+ ℂ, q = data.quasi ∧
      q (1,0) = threeShiftPeriods d hi i 1 0 ∧ q (0,1) = threeShiftPeriods d hi i 1 1 ∧
      (∀ v, data.expV ((d i).Λ v,q v) = 0) ∧
      (∀ z t, data.expV (z,t) = 0 ↔ ∃ v, (d i).Λ v = z ∧ q v = t) := by
  apply firstTowerEta data d hi i hl arch.2.1
  have ha : (d i).Λ (1,0) = data.periods.a := by rw [← hl,data.eq]; simp [FW.period]
  have hb : (d i).Λ (0,1) = data.periods.b := by rw [← hl,data.eq]; simp [FW.period]
  have extP (p q : FW.Periods) (a : p.a = q.a) (b : p.b = q.b) : p = q := by
    cases p
    cases q
    simp only at a b
    subst_vars
    rfl
  have hp : vectorArchPeriods _ _ (hi i) = data.periods := extP (vectorArchPeriods _ _ (hi i)) data.periods ha hb
  intro z _
  unfold threeShiftPair
  rw [vectorArchWp, hp, arch.1]

#print axioms firstTowerEtaArch
end Q484.Crystal.NeroFirstCopy

