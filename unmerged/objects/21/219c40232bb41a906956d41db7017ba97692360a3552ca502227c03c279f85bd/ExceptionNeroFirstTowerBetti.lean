import Q484.MixedSlots.ThreeShiftUniform
import Q484.Crystal.ExceptionNeroFirstTowerEtaArch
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
open WeierstrassCurve.Affine

theorem firstTowerBetti (data : MarkedArchClassical E e s c g₂)
    {K F : Type} [Field K] [Field F] [Algebra K F] [DecidableEq F] [Algebra F ℂ]
    {W : WeierstrassCurve.Affine K} (reference : CurveBetti W F)
    (proj : ℂ →+ Point ((W.baseChange F).baseChange ℂ))
    (ker : ∀ z, proj z = 0 ↔ ∃ a, data.Λ a = z)
    (onto : Function.Surjective proj)
    {P : Prop} (arch : 0 < (data.periods.a / data.periods.b).im ∧
      data.X = FW.wp data.periods ∧
      (∀ z, data.S z ≠ 0 → HasDerivAt data.ζ (-data.X z) z) ∧ P) :
    ∃ (bet : CurveBetti W F) (hi : LinearIndependent ℝ ![bet.Λ (1,0),bet.Λ (0,1)]),
      bet.exp = proj ∧ bet.Λ = data.Λ ∧ 0 < (bet.Λ (1,0) / bet.Λ (0,1)).im ∧
      ∀ j : Fin 3,
        let Ω := threeShiftPeriods (E := fun _ => W) (fun _ => bet) (fun _ => hi) j
        data.quasi (1,0) = Ω 1 0 ∧ data.quasi (0,1) = Ω 1 1 ∧
        (∀ v, data.expV (bet.Λ v,data.quasi v) = 0) ∧
        (∀ z t, data.expV (z,t) = 0 ↔ ∃ v, bet.Λ v = z ∧ data.quasi v = t) := by
  have ha : data.Λ (1,0) = data.periods.a := by rw [data.eq]; simp [FW.period]
  have hb : data.Λ (0,1) = data.periods.b := by rw [data.eq]; simp [FW.period]
  have ho : 0 < (data.Λ (1,0) / data.Λ (0,1)).im := by rw [ha,hb]; exact arch.1
  have inj : Function.Injective data.Λ := by
    intro u v huv
    rw [data.eq,data.eq] at huv
    exact vectorLatticeMap_injective _ _ (threeShiftOrient _ _ arch.1) huv
  let bet : CurveBetti W F := ⟨proj,data.Λ,onto,inj,ker,reference.ha⟩
  let hi := threeShiftOrient _ _ ho
  refine ⟨bet,hi,rfl,rfl,ho,?_⟩
  intro j
  obtain ⟨q,hq,h₀,h₁,src,tgt⟩ := firstTowerEtaArch data (W := fun _ => W)
    (fun _ => bet) (fun _ => hi) j rfl arch.2
  subst q
  exact ⟨h₀,h₁,src,tgt⟩

#print axioms firstTowerBetti
end Q484.Crystal.NeroFirstCopy
