import Q484.SingleCrystal.ChainRootAxisRead
namespace Q484.JointCrystal.ManyNodeVectorModel
open NumberField CategoryTheory AlgebraicGeometry Q484.Geometry Q484.AddSection Q484.AddGraph
open Q484.Local Q484.AddChange Q484.Projection.ProjectiveChart Q484.Height.MarkedProjection
open Q484.HeightFull Q484.Division Q484.Height Q484.HeightGrid WeierstrassCurve.Affine
open scoped CategoryTheory.MonObj Classical
attribute [local instance] sectionAlgebra
set_option maxHeartbeats 3700000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
variable {K F : Type} [Field K] [NumberField K] [Algebra K ℂ] [Field F] [NumberField F]
    [Algebra K F] [Algebra F ℂ] [IsScalarTower K F ℂ]
    (M : ManyNodeVectorModel K) {g₂ : K} (D : MarkedArchClassical M.E M.e M.s M.c g₂)
    (g₃ : K)
    (ρ : M.A.pointsOver ℂ ≃+ Point (((markedShort g₂ g₃).baseChange F).baseChange ℂ))

theorem chainRootAxisLaw
    (u : ℂ →+ Point (((markedShort g₂ g₃).baseChange F).baseChange ℂ))
    (hu : ∀ x, u x = ρ (D.projC x)) :
    (∀ c, D.expV (0,c) = 0 → c = 0) ∧
    (∀ x y, u x ≠ 0 → D.expV (x,y + D.ζ x) =
      vectorLocalAtZero M.E M.e M.s (ρ.symm (u x)) +
      vectorPairMap M.E (algebraMap K ℂ) (fun _ => M.c) y) ∧
    (∀ v, D.expV (D.Λ v,D.quasi v) = 0) := by
  refine ⟨D.vertical,?_,D.periodV⟩
  intro x y hx
  have hn : D.projC x ≠ 0 := by
    intro h
    exact hx ((hu x).trans ((congrArg ρ h).trans (map_zero ρ)))
  rw [hu x,ρ.symm_apply_apply]
  exact D.ch x y hn

#print axioms chainRootAxisLaw
end
end Q484.JointCrystal.ManyNodeVectorModel
