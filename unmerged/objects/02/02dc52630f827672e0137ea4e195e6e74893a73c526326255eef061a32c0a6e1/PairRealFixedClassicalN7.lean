import Q484.Crystal.PairRealFixedGeneralN7
import Q484.Crystal.PairRealInputN6
import Q484.JointCrystal.PairGuardStreamN6
import Q484.HeightFull.TwistValue
import Q484.Crystal.PairJointPrimeN6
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
theorem pairRealFixedClassicalN7 {K D H : Type} [Field K] [CharZero K]
    [Ring D] [Algebra ℚ D] [FiniteDimensional ℚ D]
    [AddCommGroup H] [Module K H] (dim : Module.finrank ℚ D = 4)
    (k : Type) [Field k] [CharZero k] [Algebra k K] [IsScalarTower ℚ k K]
    (refBasis : Basis (Fin 2) K H) (pullback : Dᵐᵒᵖ →+* Module.End K H)
    (hp : Function.Injective pullback) (d j : D) (z : k) (hz : z ≠ -z)
    (h₀ : pullback (op d) (refBasis 0) = algebraMap k K z • refBasis 0)
    (h₁ : pullback (op d) (refBasis 1) = (-algebraMap k K z) • refBasis 1)
    (anti : j*d = (-d)*j) (q : ℚ) (hq : q ≠ 0) (sq : j*j = algebraMap ℚ D q)
    (V : Fin 2 → Type) [∀ r, AddCommGroup (V r)] [∀ r, Module K (V r)]
    (v : ∀ r, Basis (Fin 2) K (V r)) (f : ∀ r, V r →ₗ[K] H)
    (u : ∀ r, Dᵐᵒᵖ →+* Module.End K (V r))
    (comm : ∀ r d, (pullback d).comp (f r) = (f r).comp (u r d))
    (det : ∀ r, (LinearMap.toMatrix (v r) refBasis (f r)).det = 1)
    {L Ω : Type} [Field L] [NumberField L] [Field Ω] [Algebra L Ω] [DecidableEq Ω]
    [Algebra Ω ℂ] [IsGalois L Ω] [Algebra L ℂ] [IsScalarTower L Ω ℂ]
    (M : Option (Fin 2) → ManyNodeVectorModel L) (g₂ g₃ : Option (Fin 2) → L)
    [∀ i, (markedShort (g₂ i) (g₃ i)).IsElliptic]
    (deg : ∀ i, (M i).E.degree = 1)
    (family : ∀ i (σ : L →ₐ[ℚ] ℂ), letI := σ.toRingHom.toAlgebra; MarkedArchClassical (M i).E (M i).e (M i).s (M i).c (g₂ i))
    (R : ∀ i, MarkedArchClassical (M i).E (M i).e (M i).s (M i).c (g₂ i))
    (betti : ∀ i, CurveBetti (markedShort (g₂ i) (g₃ i)) Ω)
    (hper : ∀ i, (betti i).Λ = (R i).Λ)
    (E : Option (Fin 2) × Fin 2 → EllipticChart (fun _ : Option (Fin 2) × Fin 2 => Empty))
    (hzeta : ∀ i, (E i).ζ = (R i.1).ζ)
    (hX : ∀ i, (E i).X = FW.wp (R i.1).periods)
    (hbase : ∀ i : Option (Fin 2) × Fin 2, algebraMap Ω ℂ (algebraMap L Ω (g₂ i.1)) = (E i).g₂)

    (hS : ∀ i, (E i).S = (R i.1).S)
    (hXC : ∀ i, (E i).X = (R i.1).X)
    (hY : ∀ i, (E i).Y = (R i.1).Y)
    (uD : ∀ i, (M i).A.pointsOver ℂ ≃+ Point (((markedShort (g₂ i) (g₃ i)).baseChange Ω).baseChange ℂ))
    (b : ∀ i, (M i).A.pointsOver Ω ≃+ Point ((markedShort (g₂ i) (g₃ i)).baseChange Ω))
    (ha : ∀ i z, (R i).S z ≠ 0 → ∃ h, (betti i).exp z = .some ((R i).X z) ((R i).Y z / 2) h)
    (hexp : ∀ i z, (betti i).exp z = uD i ((R i).projC z))
    (hcD : ∀ i a, uD i (restrictPoints (M i).A.variety (fieldTowerArrow L Ω ℂ) a) =
      complexPointEmbedding (markedShort (g₂ i) (g₃ i)) Ω (b i a))
    (hb : ∀ i (g : Ω ≃ₐ[L] Ω) z, b i (g • z) = g • b i z)
    (compat : ∀ i z x y h, b i z = .some x y h →
      ∃ hy : z.toMul.left (⊥ : PrimeSpectrum Ω) ∈ (M i).e ⁻¹ᵁ Q484.Projection.ProjectiveChart.U L 2, pivotRatios (M i).e 2 z hy = ![x,y,1])
    (orient : ∀ i, (R i).Λ (1,0) * (R i).quasi (0,1) - (R i).Λ (0,1) * (R i).quasi (1,0) = 2 * Real.pi * Complex.I) 
    {Base : Type} [Field Base] [NumberField Base]
    {p : ℕ} [Fact p.Prime] (place : Ideal (𝓞 Base)) [place.IsMaximal]
    [place.LiesOver (Ideal.span {(p : ℤ)})]
    (imag : ∃ i : L, i ^ 2 = -1)
    (fw : ∀ F : IntermediateField L Ω, ∀ [NumberField F], Q484.Local.complexBallApproximation F)
    (hg : ∀ᶠ l in cofinite, GoodPlace betti l)
    (guard : let P := fun i => twistPeriods (R i).Λ (R i).quasi
             ∀ hf : (P none).adjugate.det ≠ 0,
               PairGuardStreamN6 L p place (fun r => (LinearMap.toMatrix (v r) refBasis (f r)).transpose) (P none).adjugate (fun i => (P (some i)).adjugate) hf) :
    ∃ (A : D →+* Matrix (Fin 2) (Fin 2) K) (X : Fin 2 → Matrix (Fin 2) (Fin 2) K),
      X = (fun r => (LinearMap.toMatrix (v r) refBasis (f r)).transpose) ∧
      Submodule.span K (Set.range A) = ⊤ ∧
      (∀ d, A d = (LinearMap.toMatrix refBasis refBasis (pullback (op d))).transpose) ∧
      (∀ r, (X r).det = 1) ∧
      (∀ r d, X r * A d =
        (LinearMap.toMatrix (v r) (v r) (u r (op d))).transpose * X r) ∧
      (∃ (M : Subring D) (a e c : K),
        (∀ x : D, x ∈ Subring.closure (insert j (M : Set D))) ∧
        (∀ x ∈ M, A x ∈ cmMatrices (⊥ : IntermediateField k K).toSubfield) ∧
        a ≠ e ∧ A j * !![a,0;0,e] = !![e,0;0,a] * A j ∧
        c ∈ (⊥ : IntermediateField k K) ∧ c ≠ 0 ∧
        A (j*j) = c • (1 : Matrix (Fin 2) (Fin 2) K)) ∧
    ∃ (A : Frame ℂ) (U : Fin 2 → Frame ℂ),
      (∃ hf : A.det ≠ 0, PairGuardStreamN6 L p place X A U hf ∧
        PairClassicalN6 A U (fun i => markedShort (g₂ i) (g₃ i)) betti) ∧
      (∀ i, (markedShort (g₂ i) (g₃ i)).IsElliptic) ∧
      (∃ i : L, i ^ 2 = -1) ∧
      (∀ F : IntermediateField L Ω, ∀ [NumberField F], Q484.Local.complexBallApproximation F) ∧
      (∀ᶠ l in cofinite, GoodPlace betti l) ∧ (∀ r, A.det = (U r).det) := by
  obtain ⟨A,X,hXeq,spanA,rows,detX,inter,cm⟩ :=
    pairRealFixedGeneralN7 dim k refBasis pullback hp d j z hz h₀ h₁ anti q hq sq V v f u comm det
  subst X
  obtain ⟨hf,he,data⟩ := pairRealInputN6 M g₂ g₃ deg family R betti hper E hzeta
    hX hbase hS hXC hY uD b ha hexp hcD hb compat orient
  exact ⟨A,_,rfl,spanA,rows,detX,inter,cm,_,_,⟨hf,guard hf,data⟩,fun i => inferInstance,imag,fw,hg,he⟩

#print axioms pairRealFixedClassicalN7
end Q484.JointCrystal
