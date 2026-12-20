import Q484.SingleCrystal.CurveChosenWave
import Q484.JointCrystal.Entry75ScalarLift
import Q484.JointCrystal.Entry75UniformMultiplier
import Q484.JointCrystal.Entry75EvalComplex
import Q484.JointCrystal.Entry75GermData
import Q484.JointCrystal.Entry75LiftGraph
import Q484.JointCrystal.Entry75ExpDerivative
import Q484.JointCrystal.Entry75PeriodZeta
import Q484.JointCrystal.Entry75HalfLegendre
import Q484.JointCrystal.Entry75Differential
import Q484.JointCrystal.Entry75AnalyticPeriods
import Q484.JointCrystal.Entry75WaveWindow
open CategoryTheory.Limits
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
namespace Q484.JointCrystal
open Q484.JointCrystal Q484.CrystalFull
open Q484.Height Q484.Division
open Q484.Crystal Q484.Upper Q484.Stopping WeierstrassCurve.Affine Q484.Readout Q484.Geometry

attribute [local instance] weierstrassKernelAction weierstrassKernelUnits
open Filter Q484.Mixed Q484.Projection.ProjectiveChart

open Q484.SingleCrystal Q484.Smooth Q484.Tensor Q484.Compression Q484.MovingCompare Q484.General Q484.Scales
set_option maxHeartbeats 4800000
set_option Elab.async false
set_option backward.isDefEq.respectTransparency true
set_option maxRecDepth 8192
set_option synthInstance.maxSize 8192
local instance entry75LongBettiPrimeFact (l : Nat.Primes) : Fact l.val.Prime := ⟨l.property⟩
open Q484.Criterion NumberField
open scoped TensorProduct PeriodPair Topology
attribute [local instance] WindowTorus.group WindowTorus.comm
def entry75LongBettiData {L : Type} [Field L] [CharZero L] [DecidableEq L] [Algebra L ℂ]
    (E : WeierstrassCurve L) [E.IsElliptic] (α : AddMonoid.End E.toAffine.Point) : Prop :=
  ∃ (u : Module.End ℚ (Fin 2 → ℚ))
    (cmp : (ℂ ⊗[L] transportH1 E) ≃ₗ[ℂ] ((Fin 2 → ℚ) →ₗ[ℚ] ℂ)),
    ∀ [DecidableEq E.toAffine.FunctionField] (atlas : TraceAtlas E.toAffine)
      (pull : E.toAffine.FunctionField →ₐ[L] E.toAffine.FunctionField)
      (G : Module.End L (transportH1 E)), tracePullEval atlas α pull →
      transportCohomRealizes E E pull G → ∀ z, cmp (G.baseChange ℂ z) = (cmp z).comp u

theorem entry75LongBetti
    {L : Type} [Field L] [CharZero L] [DecidableEq L] [IsAlgClosed L] [Algebra.IsAlgebraic ℚ L]
    (liftCurve : WeierstrassCurve L) [liftCurve.IsElliptic] (α : AddMonoid.End liftCurve.toAffine.Point)
    (cohom : Module.End L (transportH1 liftCurve)) (A : Matrix (Fin 2) (Fin 2) L)
    (short : A = traceGauge (-(liftCurve.b₂/12)) * transportCohomMatrix liftCurve liftCurve cohom * traceGauge (liftCurve.b₂/12))
    (hns : ∀ n : ℤ, ∃ x, α x ≠ n • x)
    {K : Type} [Field K] [NumberField K] [Algebra K L] [IsGalois K L] [Algebra L ℂ]
    [DecidableEq K] (W₀ : WeierstrassCurve.Affine K) (href : W₀.map (algebraMap K L) = liftCurve)
    [Algebra K ℂ] [IsScalarTower K L ℂ] (reference : CurvePresentation W₀ L)
    (pp : PeriodPair) (periods : Set.range reference.Λ = (pp.lattice : Set ℂ))
    (fc : AddMonoid.End ((W₀.baseChange L).baseChange ℂ).Point)
    [((W₀.baseChange L).baseChange ℂ).toAffine.IsElliptic]
    (Tgraph : Bool × Bool → MvPolynomial Bool L)
    (haGraph : represents liftCurve Tgraph α)
    (hfGraph : represents ((W₀.baseChange L).baseChange ℂ) (MvPolynomial.map (algebraMap L ℂ) ∘ Tgraph) fc)
    (multiplier : ∃ t : ℂ, ∀ z, reference.exp (t*z) = fc (reference.exp z))

    [dec : DecidableEq liftCurve.toAffine.FunctionField] (chart : TraceAtlas liftCurve.toAffine)
    (pull : liftCurve.toAffine.FunctionField →ₐ[L] liftCurve.toAffine.FunctionField)
    (hp : tracePullEval chart α pull)
    (act : transportCohomRealizes liftCurve liftCurve pull cohom)
    (unifX : ∀ v ∉ pp.lattice, affineCoords ((W₀.baseChange L).baseChange ℂ) (reference.exp v) false =
      ℘[pp] v - algebraMap L ℂ (liftCurve.b₂/12))
    (unifY : ∀ v ∉ pp.lattice, 2*affineCoords ((W₀.baseChange L).baseChange ℂ) (reference.exp v) true +
      algebraMap L ℂ liftCurve.a₁*affineCoords ((W₀.baseChange L).baseChange ℂ) (reference.exp v) false +
      algebraMap L ℂ liftCurve.a₃ = ℘'[pp] v)
    (leg : tracePeriodZeta pp (reference.Λ (0,1) / 2) * (reference.Λ (1,0) / 2) -
      tracePeriodZeta pp (reference.Λ (1,0) / 2) * (reference.Λ (0,1) / 2) =
        Real.pi * Complex.I / 2) : entry75LongBettiData liftCurve α := by
  obtain ⟨h,h0,hlift,cont,hd0⟩ := entry75ScalarLift reference.exp fc multiplier
  have hd' := entry75ExpDerivative reference.exp reference.Λ reference.exactness pp periods fc h h0 hlift cont (deriv h 0) hd0.hasDerivAt
  have hf := entry75ComplexLift reference.exp fc _ h h0 hlift hd'
  have ne : fc ≠ 0 := by
    unfold represents at hfGraph
    letI := infinite_affine_points ((W₀.baseChange L).baseChange ℂ)
    obtain ⟨P,hP⟩ := (show ∀ᶠ P in cofinite, fc P ≠ 0 from hfGraph.mono fun _ hP => hP.2.2.1).exists
    exact fun eq => hP (by rw [eq]; rfl)
  have ker (z : ℂ) : reference.exp z = 0 ↔ z ∈ pp.lattice := by
    change _ ↔ z ∈ (pp.lattice : Set ℂ)
    rw [← periods]
    exact reference.exactness z
  have exgood : ∃ z, reference.exp z ≠ 0 ∧ reference.exp (deriv h 0*z) ≠ 0 := by
    have exy : ∃ y, fc y ≠ 0 := by
      by_contra! he
      exact ne (AddMonoidHom.ext he)
    obtain ⟨y,hy⟩ := exy
    obtain ⟨z,rfl⟩ := reference.hexp y
    exact ⟨z,fun he => hy (by rw [he,map_zero]),fun he => hy ((hf z).symm.trans he)⟩
  have base : liftCurve.map (algebraMap L ℂ) = ((W₀.baseChange L).baseChange ℂ) := by
    rw [← href]
    rfl
  obtain ⟨ev,add,mul,const,pointX,pointY,pointB,pointD⟩ := entry75EvalComplex liftCurve _ base
  obtain ⟨t,ht',hω,regular⟩ := entry75UniformMultiplier liftCurve chart α pull hp Tgraph haGraph
    ((W₀.baseChange L).baseChange ℂ) fc hfGraph reference.exp pp ker (deriv h 0) hf exgood ev
    add mul const pointX pointY pointB pointD unifX unifY
  obtain ⟨quasi,closed,hζ,dz⟩ := entry75PeriodZeta reference.exp reference.Λ reference.exactness pp periods
  have legendre := entry75HalfLegendre reference.exp reference.Λ quasi reference.hinj
    reference.exactness (tracePeriodZeta pp) (trace_period_zeta_neg pp) hζ leg
  obtain ⟨hol,ht,err,diff⟩ := entry75Differential liftCurve pull cohom act A short t hω reference.exp (tracePeriodZeta pp) (fun z => ℘[pp] z) dz (fun x => regularEval reference.exp (ev x)) regular
  rw [← ht',← ht] at hf exgood
  have nz : algebraMap L ℂ (A 0 0) ≠ 0 := by
    obtain ⟨z,_,hn⟩ := exgood
    intro hz
    exact hn (by rw [hz,zero_mul,map_zero])
  have count : Set.Countable {z | reference.exp z = 0} := by
    apply (Set.countable_range reference.Λ).mono
    exact fun z hz => (reference.exactness z).mp hz
  obtain ⟨error,he⟩ := entry75QuasiPrimitive reference.exp count closed _ _ _ nz (tracePeriodZeta pp) err diff
  obtain ⟨X,sep,nat⟩ := entry75PresentationPeriods W₀ reference liftCurve href cohom A short
    quasi hol fc ne hf (tracePeriodZeta pp) error hζ he (-1) (by decide) legendre
  let base := Pi.basisFun ℚ (Fin 2)
  let bettiAction := ((LinearMap.toMatrix base base).symm (X.map (Int.castRingHom ℚ)))
  obtain ⟨cmp,natural⟩ := entry75BettiPairing liftCurve base cohom bettiAction
    (entry75PeriodBilinear liftCurve (entry75PeriodShort liftCurve) base (entry75LatticePeriods reference.Λ quasi))
    sep nat
  exact ⟨bettiAction,cmp,fun [inst : DecidableEq liftCurve.toAffine.FunctionField] =>
      @entry75BettiOne L (Fin 2 → ℚ) _ _ _ _ _ _ _ liftCurve _ α Tgraph haGraph bettiAction cmp dec chart pull cohom hp act natural inst⟩
#print axioms entry75LongBetti
end Q484.JointCrystal
