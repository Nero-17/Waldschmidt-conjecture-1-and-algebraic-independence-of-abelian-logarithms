import Q484.HeightComplex.SchemeAffinePresentDatum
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
theorem presentFieldIdentity (x : r.A.pointsOver L) :
    mapFieldPoints (𝟙 r.A.variety) x = x := by
  exact congrArg Additive.ofMul (Category.comp_id x.toMul)

include hb hc in
theorem presentIdentity :
    Function.Injective (mapFieldPoints (𝟙 r.A.variety) : r.A.pointsOver L →+ r.A.pointsOver L) ∧
    (∀ x : r.A.pointsOver L, x ≠ 0 → (mapFieldPoints (𝟙 r.A.variety) x).toMul.left
      (⊥ : PrimeSpectrum L) ∈ e ⁻¹ᵁ U K 2) ∧
    (∀ x, r.c.symm (complexPointEmbedding W L (r.b x)) =
      restrictPoints r.A.variety (changeArrow (IsScalarTower.toAlgHom K L ℂ))
        (mapFieldPoints (𝟙 r.A.variety) x)) := by
  constructor
  · intro x y h
    rwa [r.presentFieldIdentity, r.presentFieldIdentity] at h
  constructor
  · intro x hx
    rw [r.presentFieldIdentity]
    cases he : r.b x with
    | zero => exact (hx (r.b.injective (he.trans (map_zero r.b).symm))).elim
    | some a b h => exact (hb x a b h he).choose
  · intro x
    rw [r.presentFieldIdentity,planeChange r e hb hc,AddEquiv.symm_apply_apply]

theorem presentProjection {V : Over (Spec (.of K))} (projection : V ⟶ r.A.variety)
    (f₀ : I → (G ⟶ V)) (hf : ∀ i, f₀ i ≫ projection = baseMap i) :
    ∀ i, f₀ i ≫ projection = baseMap i ≫ 𝟙 r.A.variety :=
  fun i => (hf i).trans (Category.comp_id _).symm

#print axioms presentIdentity
#print axioms presentProjection
end Q484.JointCrystal.CurvePresentation
