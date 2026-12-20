import Q484.JointCrystal.Entry74Vertical19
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
set_option maxHeartbeats 6000000
set_option synthInstance.maxHeartbeats 400000
theorem entry74ExpKernel19 {S : Type} [Fintype S] [DecidableEq S]
    {L : Type} [Field L] [NumberField L]
    
    [Algebra L ℂ] 
    (M : Option S → ManyNodeVectorModel L) (g₂ g₃ : Option S → L)
    (R : ∀ i, MarkedArchClassical (M i).E (M i).e (M i).s (M i).c (g₂ i))
    (i : Option S) (z w : ℂ) :
    (R i).expV (z,w) = 0 ↔ ∃ k, (R i).Λ k = z ∧ (R i).quasi k = w := by
  constructor
  · intro hz
    obtain ⟨k,hk⟩ := ((R i).exactness z).mp ((R i).proj z w hz)
    subst z
    refine ⟨k,rfl,sub_eq_zero.mp ((R i).vertical _ ?_)⟩
    have hh := (R i).periodV k
    have eq : ((R i).Λ k,(R i).quasi k) - ((R i).Λ k,w) = (0,(R i).quasi k - w) := by
      ext <;> simp
    rw [← eq, map_sub, hh, hz, sub_self]
  · rintro ⟨k,rfl,rfl⟩
    exact (R i).periodV k
#print axioms entry74ExpKernel19

theorem entry74Natural19 {S : Type} [Fintype S] [DecidableEq S]
    (u₀ : Q484.CrystalFull.Frame ℂ) (v₀ : S → Q484.CrystalFull.Frame ℂ)
    (hu : u₀.det ≠ 0) (hv : ∀ i, (v₀ i).det ≠ 0)
    {L Ω : Type} [Field L] [NumberField L] [Field Ω] [Algebra L Ω] [DecidableEq Ω]
    [Algebra Ω ℂ] [IsGalois L Ω]
    [Algebra L ℂ] [IsScalarTower L Ω ℂ]
    (M : Option S → ManyNodeVectorModel L) (g₂ g₃ : Option S → L)
    [∀ i, (markedShort (g₂ i) (g₃ i)).IsElliptic]
    (deg : ∀ i, (M i).E.degree = 1)
    (family : ∀ i (σ : L →ₐ[ℚ] ℂ), letI := σ.toRingHom.toAlgebra; MarkedArchClassical (M i).E (M i).e (M i).s (M i).c (g₂ i))
    (R : ∀ i, MarkedArchClassical (M i).E (M i).e (M i).s (M i).c (g₂ i))
    (betti : ∀ i, CurveBetti (markedShort (g₂ i) (g₃ i)) Ω)
    (hper : ∀ i, (betti i).Λ = (R i).Λ)
    (E : Option S × Fin 2 → EllipticChart (fun _ : Option S × Fin 2 => Empty))
    (hzeta : ∀ i, (E i).ζ = (R i.1).ζ)
    (hΛ : ∀ (i : Option S × Fin 2) (r : Fin 2), (2*Real.pi*Complex.I : ℂ) * (i.1.elim u₀ v₀)⁻¹ 0 r =
      (betti i.1).Λ (if r = 0 then (1,0) else (0,1)))
    (source : Option S → Option S)
    (f : ∀ i, (M (source i)).E.ambientPoints ℂ →+ (M i).E.ambientPoints ℂ)
    (A : Option S → (ℂ × ℂ →ₗ[ℂ] ℂ × ℂ))
    (natural : ∀ i v, (R i).expV (A i v) = f i ((R (source i)).expV v))
    (columns : ∀ (i : Option S) (r : Fin 2),
      A i ((R (source i)).Λ (if r = 0 then (1,0) else (0,1)),
        (R (source i)).quasi (if r = 0 then (1,0) else (0,1))) =
      ((2*Real.pi*Complex.I : ℂ) * (i.elim u₀ v₀)⁻¹ 0 r,
       (2*Real.pi*Complex.I : ℂ) * (i.elim u₀ v₀)⁻¹ 1 r))
    (hX : ∀ i, (E i).X = FW.wp (R i.1).periods)
    (hbase : ∀ i : Option S × Fin 2, algebraMap Ω ℂ (algebraMap L Ω (g₂ i.1)) = (E i).g₂)
    (fw : ∀ (F : IntermediateField L Ω) [NumberField F], complexBallApproximation F)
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
      ∃ hy : z.toMul.left (⊥ : PrimeSpectrum Ω) ∈ (M i).e ⁻¹ᵁ Q484.Projection.ProjectiveChart.U L 2, pivotRatios (M i).e 2 z hy = ![x,y,1]) :
    ManyPairRealField betti u₀ v₀ := by
  refine entry74Vertical19 u₀ v₀ hu hv M g₂ g₃ deg family R betti hper E hzeta hΛ ?_
    hX hbase fw hS hXC hY uD b ha hexp hcD hb compat
  intro i r
  rw [← columns i r, natural, (R (source i)).periodV, map_zero]
#print axioms entry74Natural19
end Q484.JointCrystal

