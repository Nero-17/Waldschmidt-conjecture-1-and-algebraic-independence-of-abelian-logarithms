import Q484.SingleCrystal.ChainSelectMark
import Q484.HeightComplex.MarkedEllipticChart
import Q484.HeightComplex.FactorModeColumns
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


open Q484.Height.MarkedProjection Q484.Height.ComplexFactor
variable {I : Type} [LinearOrder I]
include law cast in
theorem chainSelectRightChart (P : I → M.A.points) (hP : ∀ i, P i ≠ 0)
    (z : I → ℂ)
    (hz : ∀ i, data.projC (z i) = restrictPoints M.A.variety (fieldPointArrow K ℂ) (P i))
    (hx : ∀ i, data.X (z i) ≠ 0) (hy : ∀ i, data.Y (z i) ≠ 0)
    (hζ : ∀ t, data.S t ≠ 0 → HasDerivAt data.ζ (-data.X t) t) :
    ∃ C : EllipticChart (Labels (upperMarks (I:=I))),
      C.S = data.S ∧ C.X = data.X ∧ C.Y = data.Y ∧ C.ζ = data.ζ ∧
      C.g₂ = algebraMap K ℂ g₂ ∧
      (∀ i j, C.s i j = -2 * C.X (C.q i j) / C.Y (C.q i j)) ∧
      (∀ i (j : upperMarks i), C.q (.inl i) j = z j.val) ∧
      (∀ i (j : upperMarks i), data.projC (C.q (.inl i) j) =
        restrictPoints M.A.variety (fieldPointArrow K ℂ) (P j.val)) ∧
      (∀ i (j : upperMarks i), complexPointEmbedding (markedShort g₂ g₃) D
        (b (restrictPoints M.A.variety (fieldPointArrow K D) (P j.val))) = d.exp (C.q (.inl i) j)) := by
  let q := marks (fun (i : I) (j : upperMarks i) => z j.val)
  have good (i) (j : Labels (upperMarks (I:=I)) i) :
      data.S (q i j) ≠ 0 ∧ data.X (q i j) ≠ 0 ∧ data.Y (q i j) ≠ 0 := by
    cases i with
    | inr _ => exact Empty.elim j
    | inl i =>
      change upperMarks i at j
      change data.S (z j.val) ≠ 0 ∧ data.X (z j.val) ≠ 0 ∧ data.Y (z j.val) ≠ 0
      refine ⟨?_,hx _,hy _⟩
      rw [Ne,data.hz,hz,map_eq_zero_iff _ (fieldPoints_injective K ℂ M.A.variety)]
      exact hP _
  exact ⟨data.markedChart q (fun i j => (good i j).1) (fun i j => (good i j).2.1)
    (fun i j => (good i j).2.2) hζ,rfl,rfl,rfl,rfl,rfl,fun _ _ => rfl,fun _ _ => rfl,
    fun _ j => hz j.val,fun _ j => chainSelectMark M data u b d law cast (P j.val) (z j.val) (hz j.val)⟩
#print axioms chainSelectRightChart
end Q484.JointCrystal
