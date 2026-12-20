import Q484.MixedSlots.ThreeGridTorsionBeta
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
include hU in
theorem threeGridTorsionLabels [Normal K L] [IsGalois M L]
    (hi : ∀ i, LinearIndependent ℝ ![(d i).Λ (1,0),(d i).Λ (0,1)])
    (param : ∀ i, threeShiftParam d hi i) :
    ∃ values : A → Fin 3 × Fin 3 → M, ∀ (φ : M →+* ℂ) (γ : M ≃ₐ[K] M),
      (∀ a, algebraMap L ℂ (algebraMap M L (γ a)) = φ a) →
      ∀ y : A, let x := residuePoint (t.symm (threeGridAction t (U γ) y)).toAdd
      (∀ i, threeShiftComplexPoint d e x i ≠ 0) →
      ∀ j, φ (values y j) = threeGridVector (threeShiftPair d hi) (threeShiftArgument d e)
        (threeShiftArgumentSecond e (threeShiftPeriods d hi)) (fun k => (gridPoint x k : ℂ)) j := by
  classical
  have desc (y : A) (i : Fin 3) :
      ∃ a : Fin 3 → M, ∀ (φ : M →+* ℂ) (γ : M ≃ₐ[K] M),
        (∀ z, algebraMap L ℂ (algebraMap M L (γ z)) = φ z) →
        let x := residuePoint (t.symm (threeGridAction t (U γ) y)).toAdd
        threeShiftComplexPoint d e x i ≠ 0 →
        ∀ j, φ (a j) = threeGridVector (threeShiftPair d hi) (threeShiftArgument d e)
          (threeShiftArgumentSecond e (threeShiftPeriods d hi)) (fun k => (gridPoint x k : ℂ)) (i,j) := by
    by_cases nt : (threeShiftLabel d e t y i).val = 0
    · exact ⟨0,fun _ γ _ hn => (hn ((threeShiftLabel_zero d e t U hU γ y i).mpr nt)).elim⟩
    obtain ⟨a,ha⟩ := threeGridTorsionBeta d e U hU hi param i _ (threeShiftLabel d e t y i).property nt
    refine ⟨a,?_⟩
    intro φ γ hγ
    dsimp only
    intro _
    obtain ⟨g,hg,h⟩ := threeShiftLabels d e t U hU γ
    apply ha φ g _ _ (h y i).2.symm
    intro z
    have hc := g.restrictNormal_commutes M z
    rw [hg] at hc
    rw [← hγ,hc]
  choose a ha using desc
  exact ⟨fun y j => a y j.1 j.2,fun φ γ hγ y hn j => ha y j.1 φ γ hγ (hn j.1) j.2⟩
#print axioms threeGridTorsionLabels
end
end Q484.ChartPhysical

