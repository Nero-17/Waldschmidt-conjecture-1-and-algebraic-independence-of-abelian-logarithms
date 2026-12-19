import Q484.Katz.Entry77CMLocal
import Q484.HeightFull.VectorCubicChangeField

namespace Q484.Katz
open CategoryTheory AlgebraicGeometry Q484.Geometry Q484.Readout Q484.JointCrystal
open Q484.Projection.ProjectiveChart Q484.Height Q484.HeightFull WeierstrassCurve.Affine
open scoped CategoryTheory.MonObj Topology
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency true
variable {K L : Type} [Field K] [Field L] [Algebra K L] [DecidableEq L]
    [Algebra L ℂ] [Algebra K ℂ] [IsScalarTower K L ℂ]
    {W : WeierstrassCurve.Affine K} [(W.baseChange L).IsElliptic]
    [((W.baseChange L).baseChange ℂ).IsElliptic]
    (r : CurvePresentation W L) (e : r.A.variety.left ⟶ space (Fin 3) K)
    (b : VectorCubicRep e r.b) (c : VectorCubicRep e r.c)

include b c in
theorem entry77_cm_embedding :
    curveComplexMap W r.A r.b r.c = complexPointEmbedding W L :=
  r.planeComplexMap e (vectorCubicRepChart e r.b b).1 (vectorCubicRepChart e r.c c).1

include b c in
theorem entry77_cm_scheme_local [IsAlgClosed L]
    (u : r.A.variety ⟶ r.A.variety) [IsMonHom u]
    (f : AddMonoid.End (Point (W.baseChange L)))
    (action : ∀ y, f (r.b y) = r.b (mapFieldPoints u y))
    (h : ℂ → ℂ) (lift : ∀ᶠ z in 𝓝 (0 : ℂ),
      r.exp (h z) = r.c (mapFieldPoints u (r.c.symm (r.exp z))))
    (hol : AnalyticAt ℂ h 0) :
    ∀ x z, complexPointEmbedding W L x = r.exp z →
      complexPointEmbedding W L (f x) = r.exp (deriv h 0 * z) := by
  let fc := r.c.toAddMonoidHom.comp ((mapFieldPoints (L:=ℂ) u).comp r.c.symm.toAddMonoidHom)
  refine entry77_cm_local r.betti f fc ?_ h lift hol
  intro x
  rw [← entry77_cm_embedding r e b c]
  obtain ⟨y,rfl⟩ := r.b.surjective x
  rw [action]
  change r.c (mapFieldPoints u (r.c.symm (r.c (towerPoints K L ℂ r.A.variety
    (r.b.symm (r.b y)))))) = r.c (towerPoints K L ℂ r.A.variety (r.b.symm (r.b (mapFieldPoints u y))))
  rw [r.b.symm_apply_apply,r.b.symm_apply_apply,r.c.symm_apply_apply]
  exact congrArg r.c (congrArg Additive.ofMul (Category.assoc (towerArrow K L ℂ) y.toMul u))

#print axioms entry77_cm_embedding
#print axioms entry77_cm_scheme_local
end Q484.Katz
