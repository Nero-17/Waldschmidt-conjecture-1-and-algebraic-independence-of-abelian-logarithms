import Q484.HeightFull.RankMilneRealUniformization
import Q484.HeightFull.RankMilneAlgebraic
import Q484.HeightFull.RankMilneScalar
import Q484.HeightFull.RankMilnePeriod
import Q484.HeightFull.RankMilnePeriodBasis
import Q484.HeightFull.RankMilneRealLattice
import Q484.HeightFull.RankMilneConjPi

namespace Q484.HeightFull
open Q484.Height Q484.Crystal Filter
open scoped Classical
set_option maxHeartbeats 1800000

theorem rankMilneRealReduction
    (Regular : (E : WeierstrassCurve.Affine ℂ) → (E.Point → E.Point) → Prop)
    (regular : ∀ (W : WeierstrassCurve ℂ) [W.IsElliptic], RankMilneRegularCurve W (Regular W.toAffine))
    (scalar : RankMilneScalarSource Regular)
    (period : RankMilnePeriodSource)
    (unique : RankMilneLatticeUnique)
    (conj : RankMilneLatticeConjugate) :
    RankMilneRealUniformization := by
  intro K _ _ _ τ σ hτ E _ hE c hc hx hy ι
  obtain ⟨L,π,hg₂,hg₃,sur,ker,coords⟩ := rankMilnePeriod period (E.map τ).toAffine
  obtain ⟨Λ,hΛ,span⟩ := rankMilnePeriodBasis L
  have stable := rankMilneRealLattice τ σ hτ E hE unique conj L hg₂ hg₃
  refine ⟨π,Λ,sur,fun z => (ker z).trans (hΛ z),span,?_,?_⟩
  · exact rankMilneConjPi τ σ hτ E hE c hc hx hy L π ker coords stable
  intro f P Q h
  obtain ⟨G,reg,agree⟩ := rankMilneAlgebraic E τ (Regular _) (regular (E.map τ)) f P Q h
  obtain ⟨a,ha⟩ := rankMilneScalar Regular scalar (E.map τ).toAffine L π hg₂ hg₃ ker coords G reg
  refine ⟨a,?_⟩
  intro z x hz
  exact (ha z).trans ((congrArg G hz).trans (agree x))
#print axioms rankMilneRealReduction
end Q484.HeightFull
