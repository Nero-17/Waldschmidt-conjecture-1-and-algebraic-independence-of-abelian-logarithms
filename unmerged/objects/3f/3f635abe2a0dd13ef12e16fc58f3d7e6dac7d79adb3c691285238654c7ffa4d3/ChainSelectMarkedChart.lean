import Q484.SingleCrystal.ChainSelectLabelY
import Q484.SingleCrystal.ChainSelectRightChart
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



open Q484.Height.MarkedProjection Q484.Height.ComplexFactor Q484.Upper
variable {I : Type} [LinearOrder I]
local notation "Lab" => Labels (upperMarks (I:=I))
include law cast in
theorem chainSelectMarkedChart
    (aff : ∀ z, data.S z ≠ 0 → ∃ h, d.exp z = .some (data.X z) (data.Y z/2) h)
    (zeros : ∀ z, data.S z = 0 ↔ d.exp z = 0)
    (f : M.A.points →+ (markedShort g₂ g₃).Point)
    (ground : ∀ y, b (restrictPoints M.A.variety (fieldPointArrow K D) y) =
      abscissaPoint (markedShort g₂ g₃) (algebraMap K D) (f y))
    (P : I → M.A.points) (z : I → ℂ)
    (hz : ∀ i, data.projC (z i) = restrictPoints M.A.variety (fieldPointArrow K ℂ) (P i))
    (avoid : ∀ i, markedX (f (P i)) ≠ 0 ∧ markedY (f (P i)) ≠ 0)
    (hζ : ∀ t, data.S t ≠ 0 → HasDerivAt data.ζ (-data.X t) t) :
    ∃ (C : EllipticChart Lab) (ys : ∀ i, Lab i → K),
      C.S = data.S ∧ C.X = data.X ∧ C.Y = data.Y ∧ C.ζ = data.ζ ∧
      algebraMap K ℂ g₂ = C.g₂ ∧
      (∀ i j, C.s i j = -2 * C.X (C.q i j) / C.Y (C.q i j)) ∧
      (∀ i (j : upperMarks i), C.q (.inl i) j = z j.val) ∧
      (∀ i (j : upperMarks i), data.projC (C.q (.inl i) j) =
        restrictPoints M.A.variety (fieldPointArrow K ℂ) (P j.val)) ∧
      (∀ i (j : upperMarks i), complexPointEmbedding (markedShort g₂ g₃) D
        (b (restrictPoints M.A.variety (fieldPointArrow K D) (P j.val))) = d.exp (C.q (.inl i) j)) ∧
      (∀ i j, algebraMap K ℂ (ys i j) = C.Y (C.q i j)) := by
  obtain ⟨hx,hy,_,ey⟩ := chainSelectLabelY M data u b d law cast aff zeros f ground P z hz avoid
  have hP (i : I) : P i ≠ 0 := by
    intro e
    apply (avoid i).1
    rw [e,map_zero]
    rfl
  obtain ⟨C,hs,hx',hy',hz',hg,slope,hq,proj,exp⟩ :=
    chainSelectRightChart M data u b d law cast P hP z hz hx hy hζ
  let ys : ∀ i, Lab i → K
    | .inl _, j => markedY (f (P j.val))
    | .inr _, j => Empty.elim j
  refine ⟨C,ys,hs,hx',hy',hz',hg,slope,hq,proj,exp,?_⟩
  intro i j
  cases i with
  | inr _ => exact Empty.elim j
  | inl i =>
    rw [hy',hq]
    exact ey j.val
#print axioms chainSelectMarkedChart
end Q484.JointCrystal
