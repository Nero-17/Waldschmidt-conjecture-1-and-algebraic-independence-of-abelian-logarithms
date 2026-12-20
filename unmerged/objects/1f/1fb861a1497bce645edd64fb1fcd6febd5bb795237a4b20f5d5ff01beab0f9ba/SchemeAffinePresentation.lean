import Q484.HeightComplex.SchemeAffinePlane
import Q484.JointCrystal.CurveComplexPresentation

namespace Q484.JointCrystal.CurvePresentation
open CategoryTheory AlgebraicGeometry Q484.Geometry Q484.AddChange Q484.Local Q484.Height
open Q484.Projection.ProjectiveChart WeierstrassCurve.Affine
open scoped CategoryTheory.MonObj
set_option backward.isDefEq.respectTransparency false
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

include hb hc in
theorem planeChange (v : r.A.pointsOver L) :
    complexPointEmbedding W L (r.b v) =
      r.c (restrictPoints r.A.variety (changeArrow (IsScalarTower.toAlgHom K L ℂ)) v) := by
  let σ := IsScalarTower.toAlgHom K L ℂ
  let f := restrictPoints r.A.variety (changeArrow σ)
  change _ = r.c (f v)
  cases h : r.b v with
  | zero =>
    have hv : v = 0 := r.b.injective (h.trans (map_zero r.b).symm)
    rw [hv,map_zero,map_zero]
    rfl
  | some x y p =>
    obtain ⟨hv,hx,hy⟩ := hb v x y p h
    cases h' : r.c (f v) with
    | zero =>
      have hf : f v = 0 := r.c.injective (h'.trans (map_zero r.c).symm)
      have inj : Function.Injective f := Q484.Readout.towerPoints_injective K L ℂ r.A.variety
      have hv0 : v = 0 := inj (hf.trans (map_zero f).symm)
      rw [hv0,map_zero] at h
      cases h
    | some a b q =>
      obtain ⟨hv',ha,hb'⟩ := hc (f v) a b q h'
      have ex : a = σ x := by
        rw [← ha,← hx]
        exact (change_eval σ _ v.toMul hv hv' (hyperplaneEq e 2 0)).symm
      have ey : b = σ y := by
        rw [← hb',← hy]
        exact (change_eval σ _ v.toMul hv hv' (hyperplaneEq e 2 1)).symm
      clear ha hb'
      subst a b
      rfl

include hb hc in
theorem planeComplexMap : curveComplexMap W r.A r.b r.c = complexPointEmbedding W L := by
  apply AddMonoidHom.ext
  intro p
  have h := planeChange r e hb hc (r.b.symm p)
  rw [AddEquiv.apply_symm_apply] at h
  exact h.symm

#print axioms planeComplexMap
end Q484.JointCrystal.CurvePresentation


