import Q484.SingleCrystal.ChainSelectMark
import Q484.SingleCrystal.ChainRootGroundEquiv
import Q484.JointCrystal.CurvePureTower
namespace Q484.JointCrystal
open Q484.HeightFull WeierstrassCurve.Affine
open CategoryTheory AlgebraicGeometry Q484.Geometry Q484.Local Q484.AddSection Q484.AddChange
open Q484.Projection.ProjectiveChart Q484.HeightGrid Q484.Height
open scoped CategoryTheory.MonObj Classical
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
attribute [local instance] sectionAlgebra
variable {K D : Type} [Field K] [NumberField K] [Algebra K ℂ] [Field D] [Algebra K D]
    [Algebra D ℂ] [IsScalarTower K D ℂ] [DecidableEq D]
    (M : ManyNodeVectorModel K) {g₂ g₃ : K}
    (data : MarkedArchClassical M.E M.e M.s M.c g₂)
    (u : M.A.pointsOver ℂ ≃+ (((markedShort g₂ g₃).baseChange D).baseChange ℂ).Point)
    (b : M.A.pointsOver D ≃+ Point ((markedShort g₂ g₃).baseChange D))
    (d : CurveBetti (markedShort g₂ g₃) D)
    (law : ∀ z, d.exp z = u (data.projC z))
    (cast : ∀ a, u (restrictPoints M.A.variety (fieldTowerArrow K D ℂ) a) =
      complexPointEmbedding (markedShort g₂ g₃) D (b a))


open Q484.Height.SigmaPeriods
include law cast in
theorem chainSelectLabelY {I : Type}
    (aff : ∀ z, data.S z ≠ 0 → ∃ h, d.exp z = .some (data.X z) (data.Y z/2) h)
    (zeros : ∀ z, data.S z = 0 ↔ d.exp z = 0)
    (f : M.A.points →+ (markedShort g₂ g₃).Point)
    (ground : ∀ y, b (restrictPoints M.A.variety (fieldPointArrow K D) y) =
      abscissaPoint (markedShort g₂ g₃) (algebraMap K D) (f y))
    (P : I → M.A.points) (z : I → ℂ)
    (hz : ∀ i, data.projC (z i) = restrictPoints M.A.variety (fieldPointArrow K ℂ) (P i))
    (avoid : ∀ i, markedX (f (P i)) ≠ 0 ∧ markedY (f (P i)) ≠ 0) :
    (∀ i, data.X (z i) ≠ 0) ∧ (∀ i, data.Y (z i) ≠ 0) ∧
    (∀ i, algebraMap K ℂ (markedX (f (P i))) = data.X (z i)) ∧
    (∀ i, algebraMap K ℂ (markedY (f (P i))) = data.Y (z i)) := by
  let W := markedShort g₂ g₃
  have xy (i : I) : algebraMap K ℂ (markedX (f (P i))) = data.X (z i) ∧
      algebraMap K ℂ (markedY (f (P i))) = data.Y (z i) := by
    have eq := (chainSelectMark M data u b d law cast (P i) (z i) (hz i)).symm
    rw [ground] at eq
    have h := (avoid i).1
    generalize f (P i) = a at eq h ⊢
    have hn : abscissaPoint W (algebraMap K D) a ≠ 0 := by
      cases a with
      | zero => exact (h rfl).elim
      | some => intro r; cases r
    obtain ⟨_,hx,hy⟩ := gridAffineXY W d.exp aff zeros (abscissaPoint W (algebraMap K D) a) (z i) eq hn
    simp only [IsScalarTower.algebraMap_apply K D ℂ]
    cases a with
    | zero => exact (h rfl).elim
    | some x y hp =>
      change algebraMap D ℂ (2 * algebraMap K D y) = data.Y (z i) at hy
      change _ ∧ algebraMap D ℂ (algebraMap K D (2*y)) = _
      rw [map_mul (algebraMap K D), map_ofNat]
      exact ⟨hx,hy⟩
  refine ⟨?_,?_,fun i => (xy i).1,fun i => (xy i).2⟩
  · intro i
    rw [← (xy i).1]
    exact (map_ne_zero_iff _ (algebraMap K ℂ).injective).mpr (avoid i).1
  · intro i
    rw [← (xy i).2]
    exact (map_ne_zero_iff _ (algebraMap K ℂ).injective).mpr (avoid i).2
#print axioms chainSelectLabelY
end Q484.JointCrystal
