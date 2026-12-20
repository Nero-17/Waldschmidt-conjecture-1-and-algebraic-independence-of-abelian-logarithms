import Q484.JointCrystal.ManyPairShiftMode
import Q484.JointCrystal.ManyPairAddition
import Q484.JointCrystal.ManyPairBalls
open Filter Q484.Division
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
theorem manyPairShiftBalls {S : Type} [Fintype S] [DecidableEq S] {n d : ℕ}
    (dPhys b₀ : ℕ) (hdPhys : max (2*n+75) (b₀+3) ≤ dPhys)
    (h : Fin d ≃ Q484.CrystalFull.Letter S)
    (u₀ : Q484.CrystalFull.Frame ℂ) (v₀ : S → Q484.CrystalFull.Frame ℂ)
    (hu : u₀.det ≠ 0) (hv : ∀ i, (v₀ i).det ≠ 0)
    {L : Type} [Field L] [NumberField L]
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
    {F : Type} [Field F] [NumberField F] [Algebra L F] [IsScalarTower ℚ L F]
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
    (ok : (Fin d → ZMod (m^(2*n))) → Prop) (V : (Fin d → ZMod (m^(2*n))) → Values (F:=F) (fun _ : Option S × Fin 2 => Empty))
    (chart : Finset (Fin d → ZMod (m^(2*n))))
    (hc : chart.card * ⌊(smoothR m)⌋₊ ^ 40 ≤ Fintype.card (Fin d → ZMod (m^(2*n))))
    (hkeep : ∀ y ∉ chart, ok y)
    (hv : ∀ g, ∀ y, ok y →
      GridManyValues (orbitEmbedding τ g).toRingHom (V y) (manyPairForms h u₀ v₀) E (fun j => (grid (π g y) j : ℂ))),
    let pt := fun y => point (ok y) (V y)
    (∀ y, ok y → GridManyValues τ.toRingHom (V y) (manyPairForms h u₀ v₀) E (fun j => (grid y j : ℂ))) →
    (∀ x : HpGrid d (m^(2*n)), (∀ i, ∀ u ∈ ({0} : Finset ℂ), ∀ t,
      (manyPairForms h u₀ v₀).z i (hpComplexCenter x) - u ≠ FW.period (periods i) t) → ok x.toAdd) →
    ∀ (Acoord Bcoord Hcoord : ℝ), 0 ≤ Acoord →
    ChainShiftJetGeometry cc (smoothR m) Acoord Bcoord Hcoord
      (fun y (j : Unit × P (fun _ : Option S × Fin 2 => Empty)) => pt y j.1 j.2 / pt y j.1 (denom (fun _ : Option S × Fin 2 => Empty) j.1)) →
    Acoord ≤ (smoothR m)^132 → Bcoord ≤ (smoothR m)^132 → 0 ≤ Hcoord → Hcoord ≤ (smoothR m)^132 →
    ManyPairCanonicalData h u₀ v₀ (dPhys+8) exponent cc b₀ n₀ D₀ d₁ Q₀ F₀ (Unit × P (fun _ : Option S × Fin 2 => Empty)) m D S₀ ρ event τ ζ := by
  obtain ⟨fw,hadd⟩ := manyPairAddition E periods Λ η sigma period_eq zeros hX dlmf compact
  obtain ⟨data,_,geometry⟩ := manyPairModeReady h u₀ v₀ E periods Λ η hΛ hη sigma period_eq
    zeros (p:=2) (by decide) hv₀
  filter_upwards [manyPairShiftMode (n:=n) dPhys b₀ hdPhys h u₀ v₀ hu hv E periods fw hadd
    data g₂ ii cc 2 hn (by decide) (by omega) exponent n₀ D₀ d₁ hQ hF he ram,geometry,
    manyPairBalls h u₀ v₀ E periods Λ η hΛ hη sigma period_eq zeros hn hv₀] with m ready geom balls
  intro nz F _ _ _ _ _ _ _ hdisc D S₀ ρ τ ζ hζ hi h₂ event π grid ok V chart hc hkeep
    hvalG pt hval hgeo
  obtain ⟨badGeom,Ω,r,hr₀,hr,hbadGeom,hpoint,hbox,hb⟩ := balls
  exact ready hdisc D S₀ ρ τ ζ hζ hi h₂ event ok V hr₀ hr badGeom chart
    hbadGeom hc hkeep hpoint hbox hb (fun g _ y hy _ => hvalG g y hy) hval
    (geom (2*n) (by omega) (fun y => ok y.toAdd) hgeo)
#print axioms manyPairShiftBalls
end Q484.JointCrystal
