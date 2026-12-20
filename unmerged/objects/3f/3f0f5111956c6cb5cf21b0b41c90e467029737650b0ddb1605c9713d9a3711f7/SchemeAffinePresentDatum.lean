import Q484.HeightComplex.SchemeAffinePresentation
import Q484.HeightComplex.SchemeAffineDatum
namespace Q484.JointCrystal.CurvePresentation
open CategoryTheory AlgebraicGeometry Q484.Geometry Q484.AddChange Q484.Local Q484.Height
open Q484.Projection.ProjectiveChart WeierstrassCurve.Affine
open scoped CategoryTheory.MonObj
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 2200000

variable {K L : Type} [Field K] [Field L] [Algebra K L] [DecidableEq L]
    [Algebra L ℂ] [Algebra K ℂ] [IsScalarTower K L ℂ]
    {W : WeierstrassCurve.Affine K} (r : CurvePresentation W L)
    (e : r.A.variety.left ⟶ space (Fin 3) K)
    (hb : ∀ v x y h, r.b v = Point.some x y h →
      ∃ hv : v.toMul.left (⊥ : PrimeSpectrum L) ∈ e ⁻¹ᵁ U K 2,
        pivotRatios e 2 v hv 0 = x ∧ pivotRatios e 2 v hv 1 = y)
    (hc : ∀ v x y h, r.c v = Point.some x y h →
      ∃ hv : v.toMul.left (⊥ : PrimeSpectrum ℂ) ∈ e ⁻¹ᵁ U K 2,
        pivotRatios e 2 v hv 0 = x ∧ pivotRatios e 2 v hv 1 = y)

variable (outside : (0 : r.A.pointsOver L).toMul.left (⊥ : PrimeSpectrum L) ∉ e ⁻¹ᵁ U K 2)
    {I : Type} {J : I → Type} {G : Over (Spec (.of K))} [GrpObj G] [IsCommMonObj G]
    (baseMap : I → (G ⟶ r.A.variety)) (isMon : ∀ i, IsMonHom (baseMap i))
    (mark : ∀ i, J i → schemePoints r.A.variety (Over.mk (𝟙 (Spec (.of K)))))

noncomputable def presentDatum : MarkedProjectionData G r.A.variety L J where
  baseMap := baseMap
  isMon := isMon
  mark := mark
  curve := W
  affineOpen := e ⁻¹ᵁ U K 2
  affineX := hyperplaneEq e 2 0
  affineY := hyperplaneEq e 2 1
  nonsingular := by
    intro v hv
    cases he : r.b v with
    | zero =>
      have hv₀ : v = 0 := r.b.injective (he.trans (map_zero r.b).symm)
      subst v
      exact (outside hv).elim
    | some x y hn =>
      obtain ⟨_,hx,hy⟩ := hb v x y hn he
      change sectionValue _ (hyperplaneEq e 2 0) v.toMul.left hv = x at hx
      change sectionValue _ (hyperplaneEq e 2 1) v.toMul.left hv = y at hy
      rw [hx,hy]
      exact hn

include hc in
theorem presentDatum_chart :
    let D := r.presentDatum e hb outside baseMap isMon mark
    D.affine = ⇑r.b ∧
    (∀ v x y h, r.b v = Point.some x y h →
      ∃ hv : v.toMul.left (⊥ : PrimeSpectrum L) ∈ D.affineOpen,
        sectionValue _ D.affineX v.toMul.left hv = x ∧ sectionValue _ D.affineY v.toMul.left hv = y) ∧
    (∀ v : r.A.pointsOver L, v ≠ 0 → v.toMul.left (⊥ : PrimeSpectrum L) ∈ e ⁻¹ᵁ U K 2) ∧
    ∀ v, r.c.symm (complexPointEmbedding W L (r.b v)) =
      restrictPoints r.A.variety (changeArrow (IsScalarTower.toAlgHom K L ℂ)) v := by
  intro D
  refine ⟨D.affineModel r.b.toAddMonoidHom outside hb r.b.injective,hb,?_,?_⟩
  · intro v hv
    cases he : r.b v with
    | zero => exact (hv (r.b.injective (he.trans (map_zero r.b).symm))).elim
    | some x y h => exact (hb v x y h he).choose
  · intro v
    rw [planeChange r e hb hc,AddEquiv.symm_apply_apply]

theorem presentOutside
    (hz : (0 : r.A.pointsOver ℂ).toMul.left (⊥ : PrimeSpectrum ℂ) ∉ e ⁻¹ᵁ U K 2) :
    (0 : r.A.pointsOver L).toMul.left (⊥ : PrimeSpectrum L) ∉ e ⁻¹ᵁ U K 2 := by
  intro h
  let σ := IsScalarTower.toAlgHom K L ℂ
  let f := restrictPoints r.A.variety (changeArrow σ)
  apply hz
  rw [← map_zero f]
  exact (change_mem σ _ (0 : r.A.pointsOver L).toMul).mpr h

#print axioms presentOutside
end Q484.JointCrystal.CurvePresentation
