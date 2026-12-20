import Q484.JointCrystal.ManyPairRealKernel
namespace Q484.JointCrystal
open Q484.CrystalFull Q484.Height Q484.General Q484.Criterion
open Q484.Main Q484.Scales Q484.Stopping Q484.Upper Filter
open Q484.SingleCrystal NumberField Q484.Smooth Q484.Tensor Q484.MovingCompare
open Q484.Division Q484.Readout
attribute [local instance] primeFact weierstrassAction
open scoped Classical
set_option maxHeartbeats 3600000
set_option maxRecDepth 8192
set_option backward.isDefEq.respectTransparency true

variable {ι : Type} [Fintype ι] [DecidableEq ι]
  {K : Type} [Field K] [NumberField K]
  {Ω : Type} [Field Ω] [Algebra K Ω] [DecidableEq Ω] [Algebra Ω ℂ] [IsGalois K Ω] [CharZero Ω] [IsAlgClosed Ω]
  {E : Option ι → WeierstrassCurve.Affine K} {betti : ∀ i, CurveBetti (E i) Ω}
  {L : Type} [Field L] [CharZero L] {B : ι → Frame L} {A : Frame ℂ} {U : ι → Frame ℂ}
  {Base : Type} [Field Base] [NumberField Base]
  {prime : ℕ} [Fact prime.Prime] {place : Ideal (𝓞 Base)} [place.IsMaximal]
  [place.LiesOver (Ideal.span {(prime : ℤ)})]

theorem manyPairConditionalKernel {hf : A.det ≠ 0}
    (jet : Nonempty ι → ManyPairJetStream prime place B A U hf)
    (field : ManyPairRealField betti A U)
    (he : ∀ i, A.det = (U i).det)
    (ell : ∀ i, (E i).IsElliptic)
    (imag : ∃ i : K, i ^ 2 = -1)
    (fw : ∀ M : IntermediateField K Ω, ∀ [NumberField M], Q484.Local.complexBallApproximation M)
    (hg : ∀ᶠ l in cofinite, GoodPlace betti l)
    {Γ : Type} (planes : Q484.Spectral.PlanarInput Γ)
    (hb' : ∀ i, (B i).det = 1)
    (M : Type) [Field M] [CharZero M] [Algebra M L] [Algebra.IsAlgebraic ℚ M] [IsScalarTower ℚ M L]
    (p : MvPolynomial (Slots ι) M) :
    MvPolynomial.aeval (entries B) p = 0 ↔ p ∈ Ideal.span (Set.range (manyDet (σ:=ι) M)) :=
by
  cases isEmpty_or_nonempty ι with
  | inl empty =>
    letI : IsEmpty ι := empty
    exact many_kernel hb' algebraicIndependent_empty_type p
  | inr ne =>
    exact ManyPairJetStream.realKernel (jet ne) field he ell imag fw hg planes hb' M p

#print axioms manyPairConditionalKernel
end Q484.JointCrystal
