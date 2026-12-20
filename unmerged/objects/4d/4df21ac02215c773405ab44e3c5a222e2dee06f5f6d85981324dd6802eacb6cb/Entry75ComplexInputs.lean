import Q484.JointCrystal.Entry75LongUniform
import Q484.JointCrystal.Entry75ClassicalHalf
import Q484.JointCrystal.Entry75ChartChoice
import Q484.JointCrystal.Entry75GraphBaseComm
namespace Q484.JointCrystal
open Q484.Crystal Q484.CrystalFull WeierstrassCurve.Affine
open Q484.Height Q484.HeightFull.MarkedArchClassical
open scoped PeriodPair
set_option maxHeartbeats 2600000
theorem entry75ComplexInputs {F : Type} [Field F] [CharZero F] [DecidableEq F] [IsAlgClosed F]
    [Algebra F ℂ] (E : WeierstrassCurve F) [E.IsElliptic]
    (a : AddMonoid.End E.toAffine.Point) (T : Bool × Bool → MvPolynomial Bool F)
    (ha : represents E T a)
    (f : AddMonoid.End (E.map (algebraMap F ℂ)).toAffine.Point)
    (rat : ∃ S, represents (E.map (algebraMap F ℂ)) S f)
    (comm : ∀ x, f (Point.baseChange (W' := E.toAffine) F ℂ x) =
      Point.baseChange (W' := E.toAffine) F ℂ (a x))
    [DecidableEq E.toAffine.FunctionField]
    (pull : E.toAffine.FunctionField →ₐ[F] E.toAffine.FunctionField)
    (hu : ∃ chart : TraceAtlas E.toAffine, tracePullEval chart a pull)
    (leg : classicalLegendreRelation) (Λ : ℤ × ℤ →+ ℂ) (inj : Function.Injective Λ)
    (orient : 0 < (Λ (1,0) / Λ (0,1)).im)
    (exp : ℂ →+ (E.map (algebraMap F ℂ)).toAffine.Point) (L : PeriodPair)
    (periods : Set.range Λ = (L.lattice : Set ℂ))
    (param : ∀ v ∉ L.lattice,
      let x := ℘[L] v - (E.map (algebraMap F ℂ)).b₂ / 12
      let y := (℘'[L] v - (E.map (algebraMap F ℂ)).a₁*x - (E.map (algebraMap F ℂ)).a₃) / 2
      ∃ hn : (E.map (algebraMap F ℂ)).toAffine.Nonsingular x y, exp v = .some x y hn) :
    represents (E.map (algebraMap F ℂ)) (MvPolynomial.map (algebraMap F ℂ) ∘ T) f ∧
    tracePullEval (entry75Chart E.toAffine) a pull ∧
    (∀ v ∉ L.lattice, affineCoords (E.map (algebraMap F ℂ)).toAffine (exp v) false =
      ℘[L] v - algebraMap F ℂ (E.b₂/12)) ∧
    (∀ v ∉ L.lattice, 2*affineCoords (E.map (algebraMap F ℂ)).toAffine (exp v) true +
      algebraMap F ℂ E.a₁*affineCoords (E.map (algebraMap F ℂ)).toAffine (exp v) false +
      algebraMap F ℂ E.a₃ = ℘'[L] v) ∧
    tracePeriodZeta L (Λ (0,1) / 2) * (Λ (1,0) / 2) -
      tracePeriodZeta L (Λ (1,0) / 2) * (Λ (0,1) / 2) = Real.pi * Complex.I / 2 := by
  obtain ⟨hx,hy⟩ := entry75LongUniform E _ rfl exp L param
  exact ⟨entry75GraphBaseComm E a T ha f rat comm, (entry75ChartIff a pull).mp hu,
    hx,hy,entry75ClassicalHalf leg Λ inj L periods orient⟩
#print axioms entry75ComplexInputs
end Q484.JointCrystal
