import Q484.JointCrystal.CurveComplexPresentation
import Q484.Height.WeierstrassAction

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
namespace Q484.JointCrystal
open Q484.Height WeierstrassCurve.Affine Q484.Geometry
noncomputable section
variable {K L : Type} [Field K] [Field L] [Algebra K L] [DecidableEq L]
    [Algebra L ℂ] [Algebra K ℂ]
    {W Y : WeierstrassCurve.Affine K} (r : CurvePresentation W L)
    (e : (W.baseChange L).Point ≃+ (Y.baseChange L).Point)
    (c : ((W.baseChange L).baseChange ℂ).Point ≃+ ((Y.baseChange L).baseChange ℂ).Point)

def entry75PresentationChange : CurvePresentation Y L where
  A := r.A
  b := r.b.trans e
  c := r.c.trans c
  exp := c.toAddMonoidHom.comp r.exp
  Λ := r.Λ
  hexp := c.surjective.comp r.hexp
  hinj := r.hinj
  exactness := by
    intro v
    change c (r.exp v) = 0 ↔ _
    rw [← map_zero c, c.injective.eq_iff]
    exact r.exactness v

theorem entry75PresentationChangeGalois
    (hb : letI := weierstrassAction W L
          ∀ (g : L ≃ₐ[K] L) y, r.b (g • y) = g • r.b y)
    (he : ∀ (g : L ≃ₐ[K] L) x, e (Point.map (W' := W) g.toAlgHom x) =
      Point.map (W' := Y) g.toAlgHom (e x)) :
    letI := weierstrassAction Y L
    ∀ (g : L ≃ₐ[K] L) y, (entry75PresentationChange r e c).b (g • y) =
      g • (entry75PresentationChange r e c).b y := by
  intro inst g y
  exact (congrArg e (hb g y)).trans (he g (r.b y))

#print axioms entry75PresentationChangeGalois
end
end Q484.JointCrystal

