import Q484.JointCrystal.CurveComplexPresentation
import Q484.SingleCrystal.ChainRootPureTower

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
namespace Q484.JointCrystal
open Q484.Height WeierstrassCurve.Affine Q484.Geometry Q484.Readout Q484.Mixed
set_option maxHeartbeats 2400000
set_option backward.isDefEq.respectTransparency false

theorem entry75SchemeCommL {K L : Type} [Field K] [Field L] [Algebra K L]
    [DecidableEq L] [Algebra L ℂ] 
    (W₀ : WeierstrassCurve.Affine K) 
    (X : Over (Spec (.of L))) [GrpObj X] [IsCommMonObj X]
    (b : fieldRows X L ≃+ (W₀.baseChange L).Point)
    (c : fieldRows X ℂ ≃+ ((W₀.baseChange L).baseChange ℂ).Point)
    (liftCurve : WeierstrassCurve L) (α : AddMonoid.End liftCurve.toAffine.Point)
    (u : X ⟶ X) [IsMonHom u]
    (cast : ∀ y, Point.baseChange (W' := W₀.baseChange L) L ℂ (b y) =
      c (towerPoints L L ℂ X y))
    (action : ∀ (eq : liftCurve = W₀.baseChange L) y,
      (eq ▸ α : AddMonoid.End (W₀.baseChange L).Point) (b y) =
        b (mapFieldPoints u y)) :
    ∃! fc : AddMonoid.End ((W₀.baseChange L).baseChange ℂ).Point,
      (∀ y, fc (c y) = c (mapFieldPoints u y)) ∧
      ∀ (eq : liftCurve = W₀.baseChange L) (x : (W₀.baseChange L).Point),
        fc (Point.baseChange (W' := W₀.baseChange L) L ℂ x) =
        Point.baseChange (W' := W₀.baseChange L) L ℂ ((eq ▸ α : AddMonoid.End (W₀.baseChange L).Point) x) := by
  let fc := c.toAddMonoidHom.comp
    ((mapFieldPoints (L:=ℂ) u).comp c.symm.toAddMonoidHom)
  have eval (y : fieldRows X ℂ) : fc (c y) = c (mapFieldPoints u y) := by
    change c (mapFieldPoints u (c.symm (c y))) = _
    rw [c.symm_apply_apply]
  refine ⟨fc,⟨eval,?_⟩,?_⟩
  · intro eq x
    obtain ⟨y,rfl⟩ := b.surjective x
    have nat : towerPoints L L ℂ X (mapFieldPoints u y) =
        mapFieldPoints u (towerPoints L L ℂ X y) :=
      congrArg Additive.ofMul (Category.assoc (towerArrow L L ℂ) y.toMul u).symm
    rw [cast,eval,action eq,cast,nat]
  · intro g hg
    apply AddMonoidHom.ext
    intro x
    obtain ⟨y,rfl⟩ := c.surjective x
    exact (hg.1 y).trans (eval y).symm

#print axioms entry75SchemeCommL
end Q484.JointCrystal
