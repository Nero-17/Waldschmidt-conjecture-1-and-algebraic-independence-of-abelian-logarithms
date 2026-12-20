import Q484.HeightFull.VectorCubicChange
import Q484.HeightComplex.SchemeAffinePresentation
namespace Q484.HeightFull
open CategoryTheory AlgebraicGeometry Q484.Geometry Q484.Main Q484.AddGraph Q484.AddChange
open Q484.Projection.ProjectiveChart Q484.Curve Q484.Height WeierstrassCurve.Projective
open Q484.JointCrystal
open scoped CategoryTheory.MonObj
set_option maxHeartbeats 1500000
set_option backward.isDefEq.respectTransparency true
variable {K F : Type} [Field K] [Field F] [Algebra K F] [DecidableEq F]

def VectorCubicRep {A : AbelianVariety K}
    (e : A.variety.left ⟶ space (Fin 3) K) {W : WeierstrassCurve.Affine F}
    [W.IsElliptic] (u : A.pointsOver F ≃+ W.Point) : Prop :=
  ∀ y, ∃ P : ellipticTriple W, tripleToAffine W P = u y ∧
    (P.val 2 ≠ 0 ↔ y.toMul.left (⊥ : PrimeSpectrum F) ∈ e ⁻¹ᵁ U K 2) ∧
    ∀ h j, P.val j = P.val 2 * pivotRatios e 2 y h j

theorem vectorCubicRepChart {A : AbelianVariety K}
    (e : A.variety.left ⟶ space (Fin 3) K) {W : WeierstrassCurve.Affine F}
    [W.IsElliptic] (u : A.pointsOver F ≃+ W.Point) (rep : VectorCubicRep e u) :
    (∀ v x y h, u v = .some x y h →
      ∃ hv : v.toMul.left (⊥ : PrimeSpectrum F) ∈ e ⁻¹ᵁ U K 2,
        pivotRatios e 2 v hv 0 = x ∧ pivotRatios e 2 v hv 1 = y) ∧
    (0 : A.pointsOver F).toMul.left (⊥ : PrimeSpectrum F) ∉ e ⁻¹ᵁ U K 2 := by
  constructor
  · intro v x y h he
    obtain ⟨P,hp,hm,hc⟩ := rep v
    rw [he] at hp
    change Point.toAffine W P.val = _ at hp
    have hz : P.val 2 ≠ 0 := by
      intro hz
      rw [Point.toAffine_of_Z_eq_zero hz] at hp
      contradiction
    rw [Point.toAffine_of_Z_ne_zero ((ellipticTriple_iff W _).mpr P.property) hz,
      WeierstrassCurve.Affine.Point.some.injEq] at hp
    have hd (j : Fin 3) : pivotRatios e 2 v (hm.mp hz) j = P.val j / P.val 2 := by
      rw [hc (hm.mp hz) j, mul_div_cancel_left₀ _ hz]
    exact ⟨hm.mp hz,(hd 0).trans hp.1,(hd 1).trans hp.2⟩
  · intro hv
    obtain ⟨P,hp,hm,_⟩ := rep 0
    rw [map_zero] at hp
    change Point.toAffine W P.val = 0 at hp
    rw [Point.toAffine_of_Z_ne_zero ((ellipticTriple_iff W _).mpr P.property) (hm.mpr hv)] at hp
    contradiction

theorem vectorCubicChangeField [Algebra F ℂ] [Algebra K ℂ] [IsScalarTower K F ℂ]
    {W : WeierstrassCurve.Affine K} [(W.baseChange F).IsElliptic]
    [((W.baseChange F).baseChange ℂ).IsElliptic]
    (r : CurvePresentation W F) (e : r.A.variety.left ⟶ space (Fin 3) K)
    (b : VectorCubicRep e r.b) (c : VectorCubicRep e r.c) (v : r.A.pointsOver F) :
    complexPointEmbedding W F (r.b v) =
      r.c (restrictPoints r.A.variety (changeArrow (IsScalarTower.toAlgHom K F ℂ)) v) :=
  r.planeChange e (vectorCubicRepChart e r.b b).1 (vectorCubicRepChart e r.c c).1 v

#print axioms vectorCubicRepChart
#print axioms vectorCubicChangeField
end Q484.HeightFull
