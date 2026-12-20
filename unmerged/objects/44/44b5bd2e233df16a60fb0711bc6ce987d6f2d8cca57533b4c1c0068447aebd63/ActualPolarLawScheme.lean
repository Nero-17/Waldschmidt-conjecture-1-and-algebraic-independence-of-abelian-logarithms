import Q484.HeightFull.ActualPolarLawAxes
import Q484.HeightFull.PicIdealChord
namespace Q484.HeightFull
open CategoryTheory AlgebraicGeometry Q484.Geometry Q484.AddSection WeierstrassCurve.Affine
attribute [local instance] sectionAlgebra
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false

theorem actualPolarLawScheme {K : Type} [Field K] [Algebra K ℂ]
    (T : Over (Spec (.of K))) [LocallyOfFiniteType T.hom] [IsIntegral T.left]
    (s w t v r W l c u a b : Γ(T.left,⊤))
    (hw : w = l*s+c) (hv : v = l*t+c)
    (lead : IsUnit (1+a*l^2+b*l^3))
    (third : (1+a*l^2+b*l^3)*(s+t+u) + (2*a*l*c+3*b*l^2*c) = 0)
    (first : ∃ i : Over.mk (fieldSpecMap K ℂ) ⟶ T, ev i s ≠ 0 ∧ ev i w ≠ 0 ∧ ev i t = 0 ∧
      ev i r = -ev i s ∧ ev i W = -ev i w)
    (second : ∃ j : Over.mk (fieldSpecMap K ℂ) ⟶ T, ev j v ≠ 0)
    (points : ∀ i : Over.mk (fieldSpecMap K ℂ) ⟶ T, ev i w ≠ 0 → ev i v ≠ 0 → ev i W ≠ 0 →
      ∃ (g₂ g₃ x y X Y : ℂ) (h : (markedShort g₂ g₃).Nonsingular x y)
        (k : (markedShort g₂ g₃).Nonsingular X Y),
        let P := -(Point.some x y h + Point.some X Y k)
        ev i a = (markedShort g₂ g₃).a₄ ∧ ev i b = (markedShort g₂ g₃).a₆ ∧
        y ≠ 0 ∧ Y ≠ 0 ∧ markedY P / 2 ≠ 0 ∧
        ev i s = -x/y ∧ ev i w = -1/y ∧ ev i t = -X/Y ∧ ev i v = -1/Y ∧
        ev i r = -markedX P / (markedY P / 2)) : u = r := by
  let φ := fun p : Over.mk (fieldSpecMap K ℂ) ⟶ T => (ev p).toRingHom
  obtain ⟨nw,nv,nW,st,sr,tr⟩ := actualPolarLawAxes φ s w t v r W first second
  refine actualPolarLawDense φ ?_ s w t v r W l c u a b hw hv lead third nw nv nW st sr tr points
  intro f g eq
  apply sub_eq_zero.mp
  apply picIdealComplexExt T
  intro p
  rw [map_sub]
  exact sub_eq_zero.mpr (eq p)

#print axioms actualPolarLawScheme
end Q484.HeightFull
