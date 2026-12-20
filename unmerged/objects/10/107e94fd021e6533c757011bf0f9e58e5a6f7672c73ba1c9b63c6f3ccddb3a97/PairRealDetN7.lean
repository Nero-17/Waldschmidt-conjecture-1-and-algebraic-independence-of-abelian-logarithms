import Q484.Crystal.PairRealFixedGeometricN7
import Q484.Crystal.ExceptionCrystalAction
open scoped NumberField
open Q484.Readout
open Filter Q484.Division
open Q484.CrystalFull Q484.Crystal Q484.Height
attribute [local instance] weierstrassAction
open Q484.PositiveSection Q484.ChartPhysical Q484.Scales Q484.CompareFull Q484.MovingCompare Q484.QuantTheta
namespace Q484.JointCrystal
open Q484.Height.ComplexFactor
open Q484.Height Q484.Height.MarkedProjection Q484.HeightFull Q484.FourierCut MvPolynomial
open Q484.General Q484.Stopping Q484.Corners Q484.Upper Q484.Quant Q484.Mixed Q484.Smooth Q484.Arch
open Q484.Geometry WeierstrassCurve.Affine Q484.AddSection Q484.AddGraph Q484.Local Q484.AddChange Q484.Projection.ProjectiveChart AlgebraicGeometry Q484.HeightGrid
open scoped CategoryTheory.MonObj Classical
attribute [local instance] sectionAlgebra
set_option maxHeartbeats 2200000
set_option backward.isDefEq.respectTransparency true
set_option Elab.async false
set_option autoImplicit false
set_option maxRecDepth 8192
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 400000


open MulOpposite Module
theorem pairRealDetN7 {K D H : Type} [NormedField K] [CharZero K] [IsUltrametricDist K] [CompleteSpace K] [IsAlgClosed K]
    [Ring D] [Algebra ℚ D] [FiniteDimensional ℚ D]
    [AddCommGroup H] [Module K H] (dim : Module.finrank ℚ D = 4)
    (k : Type) [Field k] [CharZero k] [Algebra k K] [IsScalarTower ℚ k K]
    (refBasis : Basis (Fin 2) K H) (pullback : Dᵐᵒᵖ →+* Module.End K H)
    (hp : Function.Injective pullback) (d j : D) (z : k) (hz : z ≠ -z)
    (h₀ : pullback (op d) (refBasis 0) = algebraMap k K z • refBasis 0)
    (h₁ : pullback (op d) (refBasis 1) = (-algebraMap k K z) • refBasis 1)
    (anti : j*d = (-d)*j) (q : ℚ) (hq : q ≠ 0) (sq : j*j = algebraMap ℚ D q)
    {α : Type} (Y : α → Type) [∀ i, AddCommGroup (Y i)] [∀ i, Module K (Y i)]
    [∀ i, Module ℚ (Y i)] [∀ i, IsScalarTower ℚ K (Y i)]
    (w : ∀ i, Basis (Fin 2) K (Y i)) (ρ : ∀ i, D →ₐ[ℚ] Module.End K (Y i))
    (t : Fin 2 → α)
    {C : Type} [AddCommGroup C] [Module K C]
    (a : ∀ r, C ≃ₗ[K] Module.Dual K (Y (t r))) (a₀ : C ≃ₗ[K] H)
    (act : Dᵐᵒᵖ → Module.End K C)
    (atRef : ∀ d x, pullback d (a₀ x) = a₀ (act d x))
    (atEnd : ∀ r d x, pairRealFixedPullN7 (ρ (t r)) d (a r x) = a r (act d x))
    (cup : H →ₗ[K] H →ₗ[K] K) (alt : ∀ y, cup y y = 0)
    (normRef : cup (refBasis 0) (refBasis 1) = 1)
    (normEnd : ∀ r, cup (a₀ ((a r).symm ((w (t r)).dualBasis 0)))
      (a₀ ((a r).symm ((w (t r)).dualBasis 1))) = 1)
    {F Ω : Type} [Field F] [NumberField F] [Field Ω] [Algebra F Ω] [DecidableEq Ω]
    [Algebra Ω ℂ] [IsGalois F Ω] [Algebra F ℂ] [IsScalarTower F Ω ℂ]
    (M : Option (Fin 2) → ManyNodeVectorModel F) (g₂ g₃ : Option α → F)
    [∀ i : Option (Fin 2), (markedShort (g₂ (i.map t)) (g₃ (i.map t))).IsElliptic]
    (deg : ∀ i, (M i).E.degree = 1)
    (family : ∀ i (σ : F →ₐ[ℚ] ℂ), letI := σ.toRingHom.toAlgebra; MarkedArchClassical (M i).E (M i).e (M i).s (M i).c (g₂ (i.map t)))
    (R : ∀ i, MarkedArchClassical (M i).E (M i).e (M i).s (M i).c (g₂ (i.map t)))
    (betti : ∀ i : Option (Fin 2), CurveBetti (markedShort (g₂ (i.map t)) (g₃ (i.map t))) Ω)
    (hper : ∀ i, (betti i).Λ = (R i).Λ)
    (E : Option (Fin 2) × Fin 2 → EllipticChart (fun _ : Option (Fin 2) × Fin 2 => Empty))
    (hzeta : ∀ i, (E i).ζ = (R i.1).ζ)
    (hX : ∀ i, (E i).X = FW.wp (R i.1).periods)
    (hbase : ∀ i : Option (Fin 2) × Fin 2, algebraMap Ω ℂ (algebraMap F Ω (g₂ (i.1.map t))) = (E i).g₂)

    (hS : ∀ i, (E i).S = (R i.1).S)
    (hXC : ∀ i, (E i).X = (R i.1).X)
    (hY : ∀ i, (E i).Y = (R i.1).Y)
    (uD : ∀ i, (M i).A.pointsOver ℂ ≃+ Point (((markedShort (g₂ (i.map t)) (g₃ (i.map t))).baseChange Ω).baseChange ℂ))
    (b : ∀ i, (M i).A.pointsOver Ω ≃+ Point ((markedShort (g₂ (i.map t)) (g₃ (i.map t))).baseChange Ω))
    (ha : ∀ i z, (R i).S z ≠ 0 → ∃ h, (betti i).exp z = .some ((R i).X z) ((R i).Y z / 2) h)
    (hexp : ∀ i z, (betti i).exp z = uD i ((R i).projC z))
    (hcD : ∀ i a, uD i (restrictPoints (M i).A.variety (fieldTowerArrow F Ω ℂ) a) =
      complexPointEmbedding (markedShort (g₂ (i.map t)) (g₃ (i.map t))) Ω (b i a))
    (hb : ∀ i (g : Ω ≃ₐ[F] Ω) z, b i (g • z) = g • b i z)
    (compat : ∀ i z x y h, b i z = .some x y h →
      ∃ hy : z.toMul.left (⊥ : PrimeSpectrum Ω) ∈ (M i).e ⁻¹ᵁ Q484.Projection.ProjectiveChart.U F 2, pivotRatios (M i).e 2 z hy = ![x,y,1])
    (orient : ∀ i, (R i).Λ (1,0) * (R i).quasi (0,1) - (R i).Λ (0,1) * (R i).quasi (1,0) = 2 * Real.pi * Complex.I) 
    {p : ℕ} [Fact p.Prime] [Algebra F K] [NormedAlgebra ℚ_[p] K]
    (imag : ∃ i : F, i ^ 2 = -1)
    (fw : ∀ T : IntermediateField F Ω, ∀ [NumberField T], Q484.Local.complexBallApproximation T)
    (hg : ∀ᶠ l in cofinite, GoodPlace betti l)
    (guard : ∀ (place : Ideal (𝓞 F)) [place.IsMaximal] [place.LiesOver (Ideal.span {(p : ℤ)})],
      place = Q484.Division.markedPlace (algebraMap F K) →
      let P := fun i => twistPeriods (R i).Λ (R i).quasi
      ∀ hf : (P none).adjugate.det ≠ 0,
        PairGuardStreamN6 F p place (fun r => (LinearMap.toMatrix (w (t r)).dualBasis refBasis ((a r).symm.trans a₀).toLinearMap).transpose)
          (P none).adjugate (fun i => (P (some i)).adjugate) hf) :
    ∀ (place : Ideal (𝓞 F)) [place.IsMaximal] [place.LiesOver (Ideal.span {(p : ℤ)})],
      place = Q484.Division.markedPlace (algebraMap F K) →
      ∃ (A : D →+* Frame K) (X : Fin 2 → Frame K)
        (ref : WeierstrassCurve.Affine F)
        (betti : ∀ i : Option (Fin 2), CurveBetti (i.elim ref ((fun i => markedShort (g₂ (some i)) (g₃ (some i))) ∘ t)) Ω)
        (A₀ : Frame ℂ) (U₀ : Fin 2 → Frame ℂ),
        Submodule.span K (Set.range A) = ⊤ ∧
        (∀ r, (X r).det = 1) ∧
        (∀ r d, X r * A d = LinearMap.toMatrix (w (t r)) (w (t r)) (ρ (t r) d) * X r) ∧
        (∃ (M : Subring D) (j : D) (a b q : K),
          (∀ d : D, d ∈ Subring.closure (insert j (M : Set D))) ∧
          (∀ x ∈ M, A x ∈ cmMatrices (⊥ : IntermediateField k K).toSubfield) ∧
          a ≠ b ∧ A j * !![a,0;0,b] = !![b,0;0,a] * A j ∧
          q ∈ (⊥ : IntermediateField k K) ∧ q ≠ 0 ∧ A (j*j) = q • (1 : Frame K)) ∧
        (∃ hf : A₀.det ≠ 0, PairGuardStreamN6 F p place X A₀ U₀ hf ∧ PairClassicalN6 A₀ U₀ (fun i : Option (Fin 2) => i.elim ref ((fun i => markedShort (g₂ (some i)) (g₃ (some i))) ∘ t)) betti) ∧
        (∀ i : Option (Fin 2), (i.elim ref ((fun i => markedShort (g₂ (some i)) (g₃ (some i))) ∘ t)).IsElliptic) ∧
        (∃ i : F, i ^ 2 = -1) ∧
        (∀ M : IntermediateField F Ω, ∀ [NumberField M], Q484.Local.complexBallApproximation M) ∧
        (∀ᶠ l in cofinite, GoodPlace betti l) ∧
        (∀ r, A₀.det = (U₀ r).det) := by
  let f := fun r => ((a r).symm.trans a₀).toLinearMap
  have det (r : Fin 2) : (LinearMap.toMatrix (w (t r)).dualBasis refBasis (f r)).det = 1 :=
    (exceptionCrystalAction (w (t r)).dualBasis refBasis (a r) a₀ act cup alt normRef (normEnd r)).1
  have comm (r : Fin 2) (s : Dᵐᵒᵖ) : (pullback s).comp (f r) =
      (f r).comp (pairRealFixedPullN7 (ρ (t r)) s) := by
    apply LinearMap.ext
    intro y
    obtain ⟨x,rfl⟩ := (a r).surjective y
    change pullback s (a₀ ((a r).symm (a r x))) =
      a₀ ((a r).symm (pairRealFixedPullN7 (ρ (t r)) s (a r x)))
    rw [(a r).symm_apply_apply, atRef, atEnd, (a r).symm_apply_apply]
  exact pairRealFixedGeometricN7 (p := p) dim k refBasis pullback hp d j z hz h₀ h₁
    anti q hq sq Y w ρ t f comm det M g₂ g₃ deg family R betti hper E hzeta hX
    hbase hS hXC hY uD b ha hexp hcD hb compat orient imag fw hg guard

#print axioms pairRealDetN7
end Q484.JointCrystal
