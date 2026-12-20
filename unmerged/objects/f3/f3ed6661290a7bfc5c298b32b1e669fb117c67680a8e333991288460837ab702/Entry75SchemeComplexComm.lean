import Q484.JointCrystal.CurveComplexPresentation
import Q484.SingleCrystal.ChainRootPureTower

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
namespace Q484.JointCrystal
open Q484.Height WeierstrassCurve.Affine Q484.Geometry Q484.Readout Q484.Mixed
set_option maxHeartbeats 2400000
set_option backward.isDefEq.respectTransparency false

theorem entry75SchemeComplexComm {K L : Type} [Field K] [Field L] [Algebra K L]
    [DecidableEq L] [Algebra L ℂ] [Algebra K ℂ] [IsScalarTower K L ℂ]
    (W₀ : WeierstrassCurve.Affine K) (reference : CurvePresentation W₀ L)
    (liftCurve : WeierstrassCurve L) (α : AddMonoid.End liftCurve.toAffine.Point)
    (u : reference.A.variety ⟶ reference.A.variety) [IsMonHom u]
    (cast : ∀ y, Point.baseChange (W' := W₀.baseChange L) L ℂ (reference.b y) =
      reference.c (towerPoints K L ℂ reference.A.variety y))
    (action : ∀ (eq : liftCurve = W₀.baseChange L) y,
      (eq ▸ α : AddMonoid.End (W₀.baseChange L).Point) (reference.b y) =
        reference.b (mapFieldPoints u y)) :
    ∃! fc : AddMonoid.End ((W₀.baseChange L).baseChange ℂ).Point,
      (∀ y, fc (reference.c y) = reference.c (mapFieldPoints u y)) ∧
      ∀ (eq : liftCurve = W₀.baseChange L) (x : (W₀.baseChange L).Point),
        fc (Point.baseChange (W' := W₀.baseChange L) L ℂ x) =
        Point.baseChange (W' := W₀.baseChange L) L ℂ ((eq ▸ α : AddMonoid.End (W₀.baseChange L).Point) x) := by
  let fc := reference.c.toAddMonoidHom.comp
    ((mapFieldPoints (L:=ℂ) u).comp reference.c.symm.toAddMonoidHom)
  have eval (y : reference.A.pointsOver ℂ) : fc (reference.c y) = reference.c (mapFieldPoints u y) := by
    change reference.c (mapFieldPoints u (reference.c.symm (reference.c y))) = _
    rw [reference.c.symm_apply_apply]
  refine ⟨fc,⟨eval,?_⟩,?_⟩
  · intro eq x
    obtain ⟨y,rfl⟩ := reference.b.surjective x
    have nat : towerPoints K L ℂ reference.A.variety (mapFieldPoints u y) =
        mapFieldPoints u (towerPoints K L ℂ reference.A.variety y) :=
      congrArg Additive.ofMul (Category.assoc (towerArrow K L ℂ) y.toMul u).symm
    rw [cast,eval,action eq,cast,nat]
  · intro g hg
    apply AddMonoidHom.ext
    intro x
    obtain ⟨y,rfl⟩ := reference.c.surjective x
    exact (hg.1 y).trans (eval y).symm

#print axioms entry75SchemeComplexComm
end Q484.JointCrystal
