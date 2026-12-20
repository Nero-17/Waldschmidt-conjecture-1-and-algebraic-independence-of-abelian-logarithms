import Q484.Crystal.PairRealDetN7
import Q484.Crystal.PairRealCommN7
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
def PairRealCupDataN7 {K D F α : Type} [NormedField K] [CharZero K] [IsUltrametricDist K]
    [CompleteSpace K] [IsAlgClosed K] [Ring D] [Algebra ℚ D] [FiniteDimensional ℚ D]
    (k : Type) [Field k] [CharZero k] [Algebra k K] [IsScalarTower ℚ k K]
    [Field F] [NumberField F] (Ω : Type) [Field Ω] [Algebra F Ω] [DecidableEq Ω]
    [Algebra Ω ℂ] [IsGalois F Ω] [Algebra F ℂ] [IsScalarTower F Ω ℂ]
    (p : ℕ) [Fact p.Prime] [Algebra F K] [NormedAlgebra ℚ_[p] K]
    (g₂ g₃ : Option α → F) (t : Fin 2 → α)
    {Z : α → Type} [∀ i, AddCommGroup (Z i)] [∀ i, Module K (Z i)]
    [∀ i, Module ℚ (Z i)] [∀ i, IsScalarTower ℚ K (Z i)] (w : ∀ i, Basis (Fin 2) K (Z i)) (ρ : ∀ i, D →ₐ[ℚ] Module.End K (Z i)) : Prop :=
  ∀ target : Prop, (∀ (H : Type) [AddCommGroup H] [Module K H] (dim : Module.finrank ℚ D = 4)
    (refBasis : Basis (Fin 2) K H) (pullback : Dᵐᵒᵖ →+* Module.End K H)
    (hp : Function.Injective pullback) (d j : D) (z : k) (hz : z ≠ -z)
    (h₀ : pullback (op d) (refBasis 0) = algebraMap k K z • refBasis 0)
    (h₁ : pullback (op d) (refBasis 1) = (-algebraMap k K z) • refBasis 1)
    (anti : j*d = (-d)*j) (q : ℚ) (hq : q ≠ 0) (sq : j*j = algebraMap ℚ D q)
    (C : Type) [AddCommGroup C] [Module K C] [Module ℚ C] [IsScalarTower ℚ K C]
    (ρ₀ : D →ₐ[ℚ] Module.End K C)
    (a₀ : Module.Dual K C ≃ₗ[K] H)
    (atRef : ∀ d x, pullback d (a₀ x) = a₀ (pairRealFixedPullN7 ρ₀ d x))
    (comparison : ∀ r, C ≃ₗ[K] Z (t r))
    (natural : ∀ r d x, comparison r (ρ₀ d x) = ρ (t r) d (comparison r x))
    (cup : H →ₗ[K] H →ₗ[K] K) (alt : ∀ y, cup y y = 0)
    (normRef : cup (refBasis 0) (refBasis 1) = 1)
    (normEnd : ∀ r, cup (a₀ ((comparison r).dualMap ((w (t r)).dualBasis 0)))
      (a₀ ((comparison r).dualMap ((w (t r)).dualBasis 1))) = 1)
    (M : Option (Fin 2) → ManyNodeVectorModel F)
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
    (imag : ∃ i : F, i ^ 2 = -1)
    (fw : ∀ T : IntermediateField F Ω, ∀ [NumberField T], Q484.Local.complexBallApproximation T)
    (hg : ∀ᶠ l in cofinite, GoodPlace betti l)
    (guard : ∀ (place : Ideal (𝓞 F)) [place.IsMaximal] [place.LiesOver (Ideal.span {(p : ℤ)})],
      place = Q484.Division.markedPlace (algebraMap F K) →
      let P := fun i => twistPeriods (R i).Λ (R i).quasi
      ∀ hf : (P none).adjugate.det ≠ 0,
        PairGuardStreamN6 F p place (fun r => (LinearMap.toMatrix (w (t r)).dualBasis refBasis ((comparison r).dualMap.trans a₀).toLinearMap).transpose)
          (P none).adjugate (fun i => (P (some i)).adjugate) hf), target) → target
end Q484.JointCrystal

namespace Q484.Crystal
open MulOpposite
open Q484.HeightFull Q484.Height.MarkedProjection
open scoped NumberField
open Filter Q484.Height Q484.General Q484.Main Q484.Scales Q484.Stopping Q484.Upper Q484.Criterion Q484.CrystalFull Q484.JointCrystal Module MvPolynomial
variable {K α κ γ : Type} [NormedField K] [CharZero K] [IsUltrametricDist K] [CompleteSpace K]
variable (k : Type) [Field k] [CharZero k] [Algebra k K]
  [Algebra.IsAlgebraic ℚ k] [IsScalarTower ℚ k K]

set_option maxHeartbeats 2200000
open NeroFirstCopy Q484.MixedSlots
theorem pairRealCupN7 [IsAlgClosed k] (flux : Q484.Spectral.fixedTerminalFlux Q484.OneEquation.ordinaryTargets) (seed : ∃ cost, (Q484.Tensor.probeEuclideanTarget cost).ordinary) [IsAlgClosed K] [DecidableEq α] (p : ℕ) {F : Type} [Field F] [NumberField F] {Ω : Type} [Field Ω] [Algebra F Ω] [DecidableEq Ω] [Algebra Ω ℂ] [IsGalois F Ω] [Algebra F ℂ] [IsScalarTower F Ω ℂ] [CharZero Ω] [IsAlgClosed Ω] [Fact p.Prime] [Algebra F K] (root : F) (hroot : root^2 = -3) [NormedAlgebra ℚ_[p] K] {Γ : Type} (planes : Q484.Spectral.PlanarInput Γ) (g₂ g₃ : Option α → F) (cls : WeierstrassCurve.Affine F → γ)
    (E H : α → Type) [∀ i, AddCommGroup (E i)] [∀ i, Module K (E i)] [∀ i, Module ℚ (E i)] [∀ i, IsScalarTower ℚ K (E i)]
    [∀ i, AddCommGroup (H i)] [∀ i, Module K (H i)] [∀ i, Module ℚ (H i)] [∀ i, IsScalarTower ℚ K (H i)]
    (w : ∀ i, Basis (Fin 2) K (E i)) (b : ∀ i, Basis (Fin 2) K (H i))
    (e : ∀ i, E i ≃ₗ[K] H i) {D : Type} [Ring D] [Algebra ℚ D] [FiniteDimensional ℚ D]
    (ρ : ∀ i, D →ₐ[ℚ] Module.End K (E i))
    (basis : κ → D) (span : Submodule.span ℚ (Set.range basis) = ⊤)
    (coeff : α → κ → Matrix (Fin 2) (Fin 2) k)
    (action : ∀ i d j, e i (ρ i (basis d) ((e i).symm (b i j))) =
      ∑ a, algebraMap k K (coeff i d a j) • b i a)
    (L : ∀ i, Submodule K (E i)) (hL : ∀ i, L i = Submodule.span K {w i 0})
    (v : ∀ i, E i) (hv : ∀ i, v i ∈ L i) (hn : ∀ i, v i ≠ 0) :
    let N := fun i d => LinearMap.toMatrix (w i) (w i) (ρ i d)
    (p ≠ 3 → ∀ t : Fin 2 → α, Function.Injective (cls ∘ (fun i => Q484.HeightFull.markedShort (g₂ (some i)) (g₃ (some i))) ∘ t) → PairRealCupDataN7 k Ω p g₂ g₃ t w ρ) →
    (p = 3 → ∃ (R : D →ₐ[ℚ] Frame K) (ζ j : D) (U : α → Frame K),
      ζ ^ 2 + ζ + 1 = 0 ∧ j * ζ = ζ ^ 2 * j ∧ j ^ 2 = -1 ∧
      (∀ i, (U i).det = 1) ∧ (∀ i x, U i * N i x = R x * U i) ∧
      R (2*ζ+1) = !![algebraMap F K root,0;0,-algebraMap F K root] ∧
      ∃ (W : Fin 3 → WeierstrassCurve.Affine F) (d : ∀ j, CurveBetti (W j) Ω)
        (hi : ∀ j, LinearIndependent ℝ ![(d j).Λ (1,0),(d j).Λ (0,1)])
        (i₀ : Fin 3) (u : ℂ), u^2+u+1 = 0 ∧ algebraMap F ℂ root = 1+2*u ∧
      pairCMShortModelN6 d hi i₀ u ∧
      let P₀ := threeShiftPeriods d hi i₀
      ∀ i : α, let t : Finset α := {i}
      ∃ (r : Fin t.card ≃ ↥t) (δ : ℂ) (P : Fin t.card → Frame ℂ)
        (P' : Fin t.card × Fin 4 → Frame ℂ)
        (A : Fin t.card × Fin 4 → Frame F) (B : Fin t.card × Fin 4 → Frame ℚ)
,
        δ ≠ 0 ∧ (∀ l, (P l).det = δ) ∧ (∀ l, (A l).det = 1) ∧
        (∀ l, (B l).det = 1) ∧
        (∀ l, (A l).map (algebraMap F ℂ) * P l.1 = P' l * (B l).map (Rat.castHom ℂ)) ∧
        P₀.det = δ ∧
        ∃ V : Fin t.card × Fin 4 → Frame K,
          (∀ l, V l * ((firstQuotientScale l.2 : F) • A l).map (algebraMap F K) =
            R (firstQuotientArrow (2*ζ+1) j l.2) * U (r l.1)) ∧
          firstFixedWindows V δ P' P₀ A B (algebraMap F K)) →
    let exceptional := {i | ∃ (c : K) (a : Fin 2 → k), c ≠ 0 ∧
      ∀ j, (b i).dualBasis j (e i (v i)) = c * algebraMap k K (a j)}
    ((cls ∘ (fun i => Q484.HeightFull.markedShort (g₂ (some i)) (g₃ (some i)))) '' exceptional).Subsingleton ∧ (p = 3 → exceptional = ∅) := by


  intro N pair three
  refine pairFixedMarkedN6 (Ω := Ω) k flux seed p root hroot planes (fun i => Q484.HeightFull.markedShort (g₂ (some i)) (g₃ (some i))) cls E H w b e ρ
    basis span coeff action L hL v hv hn ?_ three
  intro hp place hm ho eq t ht
  refine pair hp t ht _ ?_
  intro H' hH hK dim refBasis pullback inj d j z hz h₀ h₁ anti q hq sq
    C hC hCK hCQ hCT ρ₀ a₀ atRef comparison natural cup alt normRef normEnd
    M elliptic deg family R betti hper charts hzeta hX hbase hS hXC hY uD bt ha hexp
    hcD hb compat orient imag fw hg guard
  have comm := pairRealCommN7 ρ₀ ρ t (fun r => (comparison r).toLinearMap) natural
  have atEnd (r : Fin 2) (s : Dᵐᵒᵖ) (x : Module.Dual K C) :
      pairRealFixedPullN7 (ρ (t r)) s ((comparison r).dualMap.symm x) =
        (comparison r).dualMap.symm (pairRealFixedPullN7 ρ₀ s x) := by
    apply (comparison r).dualMap.injective
    rw [LinearEquiv.apply_symm_apply]
    have h := LinearMap.congr_fun (comm r s) ((comparison r).dualMap.symm x)
    change pairRealFixedPullN7 ρ₀ s ((comparison r).dualMap ((comparison r).dualMap.symm x)) =
      (comparison r).dualMap (pairRealFixedPullN7 (ρ (t r)) s ((comparison r).dualMap.symm x)) at h
    rw [LinearEquiv.apply_symm_apply] at h
    exact h.symm
  exact pairRealDetN7 (p := p) dim k refBasis pullback inj d j z hz h₀ h₁ anti q hq sq
    E w ρ t (fun r => (comparison r).dualMap.symm) a₀ (pairRealFixedPullN7 ρ₀)
    atRef atEnd cup alt normRef normEnd
    M g₂ g₃ deg family R betti hper charts hzeta hX hbase hS hXC hY uD bt
    ha hexp hcD hb compat orient imag fw hg guard place eq

#print axioms pairRealCupN7
end Q484.Crystal
