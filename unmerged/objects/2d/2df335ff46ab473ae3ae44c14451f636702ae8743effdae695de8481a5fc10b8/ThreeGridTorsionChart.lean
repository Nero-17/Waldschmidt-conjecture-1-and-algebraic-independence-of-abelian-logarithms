import Q484.MixedSlots.ThreeGridTorsionLabels
namespace Q484.ChartPhysical
open Q484.Height Q484.JointCrystal Q484.MixedSlots Q484.Crystal WeierstrassCurve.Affine
attribute [local instance] weierstrassAction
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 6000
variable {K L : Type} [Field K] [Field L] [Algebra K L] [DecidableEq L] [Algebra L ℂ]
  {N : ℕ} [NeZero N] {E : Fin 3 → WeierstrassCurve.Affine K}
  (d : ∀ i, CurveBetti (E i) L) (e : Fin 6 ≃ Fin 3 × Fin 2)
  {A : Type} (t : Multiplicative (Fin 6 → ZMod N) ≃ A)
  {M : Type} [Field M] [Algebra K M] [Algebra M L] [IsScalarTower K M L] [Normal K M]
  (U : (M ≃ₐ[K] M) →* (Matrix (Fin 6) (Fin 6) (ZMod N))ˣ)
  (hU : ∀ g : L ≃ₐ[K] L, (U (g.restrictNormal M)).val =
      (threeShiftColumn (fun i => (d i).finiteMatrix N (NeZero.ne N) g)).submatrix e e)
open Q484.FourierCut Q484.Mixed
open scoped PeriodPair
open scoped Classical
include hU in
theorem threeGridTorsionChart [Normal K L] [IsGalois M L]
    (hi : ∀ i, LinearIndependent ℝ ![(d i).Λ (1,0),(d i).Λ (0,1)])
    (param : ∀ i, threeShiftParam d hi i) :
    ∃ values : A → Fin 3 × Fin 3 → M, ∃ coords : (Fin 6 → Fin N) → Fin 3 × Fin 3 → ℂ,
      (∀ (φ : M →+* ℂ) (γ : M ≃ₐ[K] M),
      (∀ a, algebraMap L ℂ (algebraMap M L (γ a)) = φ a) →
      ∀ y j, φ (values y j) = coords (residuePoint (t.symm (threeGridAction t (U γ) y)).toAdd) j) ∧
      (∀ x, (∀ i, threeShiftComplexPoint d e x i ≠ 0) →
        coords x = threeGridVector (threeShiftPair d hi) (threeShiftArgument d e)
          (threeShiftArgumentSecond e (threeShiftPeriods d hi)) (fun k => (gridPoint x k : ℂ))) := by
  obtain ⟨a,ha⟩ := threeGridTorsionLabels d e t U hU hi param
  refine ⟨fun y j => if ∀ i, (threeShiftLabel d e t y i).val ≠ 0 then a y j else 0,
    fun x => if ∀ i, threeShiftComplexPoint d e x i ≠ 0 then
      threeGridVector (threeShiftPair d hi) (threeShiftArgument d e)
        (threeShiftArgumentSecond e (threeShiftPeriods d hi)) (fun k => (gridPoint x k : ℂ))
      else 0,?_,fun x hn => ite_eq_left hn⟩
  intro φ γ hγ y j
  dsimp only
  have iffok : (∀ i, (threeShiftLabel d e t y i).val ≠ 0) ↔
      ∀ i, threeShiftComplexPoint d e (residuePoint (t.symm (threeGridAction t (U γ) y)).toAdd) i ≠ 0 :=
    forall_congr' fun i => (not_congr (threeShiftLabel_zero d e t U hU γ y i)).symm
  by_cases h : ∀ i, (threeShiftLabel d e t y i).val ≠ 0
  · rw [ite_eq_left h,ite_eq_left (iffok.mp h)]
    exact ha φ γ hγ y (iffok.mp h) j
  · rw [ite_eq_right h,ite_eq_right (mt iffok.mpr h),map_zero] <;> rfl
#print axioms threeGridTorsionChart
end
end Q484.ChartPhysical


