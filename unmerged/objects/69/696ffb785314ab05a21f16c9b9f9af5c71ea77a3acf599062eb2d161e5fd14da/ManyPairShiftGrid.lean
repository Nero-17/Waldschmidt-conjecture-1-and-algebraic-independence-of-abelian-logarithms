import Q484.JointCrystal.ManyPairShiftBalls
import Q484.JointCrystal.ManyPairGridSafe
import Q484.JointCrystal.ManyPairChartEventually
import Q484.JointCrystal.ManyPairPoints
open Filter Q484.Division
open Q484.CrystalFull Q484.Crystal Q484.Height
attribute [local instance] weierstrassAction
open Q484.PositiveSection Q484.ChartPhysical Q484.Scales Q484.CompareFull Q484.MovingCompare Q484.QuantTheta
namespace Q484.JointCrystal
open Q484.Height.ComplexFactor
open Q484.Height Q484.Height.MarkedProjection Q484.HeightFull Q484.FourierCut MvPolynomial
open Q484.General Q484.Stopping Q484.Corners Q484.Upper Q484.Quant Q484.Mixed Q484.Smooth Q484.Arch
open scoped Classical
set_option maxHeartbeats 2200000
set_option backward.isDefEq.respectTransparency true
set_option Elab.async false
set_option autoImplicit false
set_option maxRecDepth 8192
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 6000000
set_option synthInstance.maxHeartbeats 400000
theorem manyPairShiftGrid {S : Type} [Fintype S] [DecidableEq S] {n d : ℕ}
    (dPhys b₀ : ℕ) (hdPhys : max (2*n+75) (b₀+3) ≤ dPhys)
    (h : Fin d ≃ Q484.CrystalFull.Letter S)
    (u₀ : Q484.CrystalFull.Frame ℂ) (v₀ : S → Q484.CrystalFull.Frame ℂ)
    (hu : u₀.det ≠ 0) (hv : ∀ i, (v₀ i).det ≠ 0)
    {L Ω : Type} [Field L] [NumberField L] [Field Ω] [Algebra L Ω] [DecidableEq Ω]
    [Algebra Ω ℂ] [IsGalois L Ω]
    {W : Option S → WeierstrassCurve.Affine L} (betti : ∀ i, CurveBetti (W i) Ω)
    (E : Option S × Fin 2 → EllipticChart (fun _ : Option S × Fin 2 => Empty))
    (periods : Option S × Fin 2 → FW.Periods)
    (Λ η : Option S × Fin 2 → ℤ × ℤ →+ ℂ)
    (hΛ : ∀ (i : Option S × Fin 2) (r : Fin 2), (2*Real.pi*Complex.I : ℂ) * (i.1.elim u₀ v₀)⁻¹ 0 r =
      Λ i (if r = 0 then (1,0) else (0,1)))
    (hη : ∀ (i : Option S × Fin 2) (r : Fin 2), (2*Real.pi*Complex.I : ℂ) * (i.1.elim u₀ v₀)⁻¹ 1 r =
      η i (if r = 0 then (1,0) else (0,1)))
    (sigma : ∀ i, SigmaPeriods (E i).S (Λ i) (η i))
    (period_eq : ∀ i k, Λ i k = FW.period (periods i) k)
    (zeros : ∀ i z, (E i).S z = 0 → ∃ k, z = FW.period (periods i) k)
    (hX : ∀ i, (E i).X = FW.wp (periods i))
    (dlmf : Q484.HeightFull.MarkedArchClassical.DlmfZetaPrime)
    (compact : ∀ i, FW.RainerCompact (periods i))
    (g₂ : Option S × Fin 2 → L) (ii : L)
    (cc : ℕ) (hn : 1 ≤ n) (hv₀ : 154 ≤ b₀)
    (exponent n₀ D₀ d₁ : ℕ) {Q₀ F₀ : ℝ} (hQ : 1 ≤ Q₀) (hF : 0 ≤ F₀)
    (he : 60*(dPhys+8) ≤ exponent) (ram : Finset ℕ) :
    ∀ᶠ m : ℕ in atTop, ∀ [NeZero (m^(2*n))]
    (F : IntermediateField L Ω) [NumberField F] [IsScalarTower ℚ L F] [DecidableEq F]
    [FiniteDimensional L F] [IsGalois L F] [Fintype (F ≃ₐ[L] F)]
    (hdisc : (Module.finrank ℚ F : ℝ) + rootDiscr F ≤
      divisionBoundConstant L ram * ((m^(2*n):ℕ):ℝ) ^ (1 + 4 * (Fintype.card S + 1) + 1))
    (D : ℕ)
    (S₀ : AddSubgroup ((Fin (2*n) → Q484.CrystalFull.Letter S) → ZMod (m^(2*n))))
    (ρ : (F ≃ₐ[L] F) →* CoordinateAut (Q484.CrystalFull.Letter S) (m^(2*n)))
    (τ : F →ₐ[ℚ] ℂ)
    (ζ : F) (hζ : τ ζ = ZMod.stdAddChar (1 : ZMod (m^(2*n)))) (hi : τ (algebraMap L F ii) = Complex.I)
    (h₂ :  ∀ i, τ (algebraMap L F (g₂ i)) = (E i).g₂)
    (event : (F ≃ₐ[L] F) → Prop),
    let π := fun g => (curveBoxTransport (manyNodeBoxMatrix (m^(2*n)) h (ρ g)).val (manyNodeBoxMatrix (m^(2*n)) h (ρ g)).isUnit).toEquiv
    let grid := fun y => Q484.FourierCut.gridPoint (torsionEquiv d (m^(2*n)) y)
    ∀
    (pts : (Fin d → ZMod (m^(2*n))) → ManyNodePoints W F (m^(2*n)))
    (hpts : ∀ y i j, WeierstrassCurve.Affine.Point.map (W' := W i) (IsScalarTower.toAlgHom L F Ω)
      (pts y i j).val = (manyNodeDecode betti (m^(2*n)) (y ∘ h.symm) i j).val)
    (hact : ∀ g y i j, pts (π g y) i j = torsionTranslate (m^(2*n)) g (pts y i j))
    (B : (Fin d → ZMod (m^(2*n))) → Option S × Fin 2 → F)
    (hB : ∀ g, ∀ y, manyPairValid pts y → ∀ i, g (B y i) = B (π g y) i),
    let pt := fun y => point (manyPairValid pts y) (manyPairValues pts B y)
    (∀ y, manyPairValid pts y → GridManyValues τ.toRingHom (manyPairValues pts B y)
      (manyPairForms h u₀ v₀) E (fun j => (grid y j : ℂ))) →
    ∀ (Acoord Bcoord Hcoord : ℝ), 0 ≤ Acoord →
    ChainShiftJetGeometry cc (smoothR m) Acoord Bcoord Hcoord
      (fun y (j : Unit × P (fun _ : Option S × Fin 2 => Empty)) => pt y j.1 j.2 / pt y j.1 (denom (fun _ : Option S × Fin 2 => Empty) j.1)) →
    Acoord ≤ (smoothR m)^132 → Bcoord ≤ (smoothR m)^132 → 0 ≤ Hcoord → Hcoord ≤ (smoothR m)^132 →
    ManyPairCanonicalData h u₀ v₀ (dPhys+8) exponent cc b₀ n₀ D₀ d₁ Q₀ F₀ (Unit × P (fun _ : Option S × Fin 2 => Empty)) m D S₀ ρ event τ ζ := by
  filter_upwards [manyPairShiftBalls (n:=n) dPhys b₀ hdPhys h u₀ v₀ hu hv E periods
    Λ η hΛ hη sigma period_eq zeros hX dlmf compact g₂ ii cc hn hv₀ exponent n₀ D₀ d₁
    hQ hF he ram, manyPairChartEventually h hn] with m ready hc
  intro nz F _ _ _ _ _ _ hdisc D S₀ ρ τ ζ hζ hi h₂ event π grid pts hpts hact B hB pt hval
  have hkeep := manyPairChartKeep h (m^(2*n)) betti F pts hpts
  have hsafe := manyPairGridSafe h u₀ v₀ (m^(2*n)) betti F pts hpts periods
    (S:=fun _ => ({0} : Finset ℂ)) (fun _ => by simp)
  have all := manyPairGridAll pts B τ (manyPairForms h u₀ v₀) E π grid hact hB hval
  exact ready (F:=F) hdisc D S₀ ρ τ ζ hζ hi h₂ event (manyPairValid pts)
    (manyPairValues pts B) (manyPairChartSet h (m^(2*n))) hc hkeep all hval hsafe
#print axioms manyPairShiftGrid
end Q484.JointCrystal
