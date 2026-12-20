import Q484.JointCrystal.ManyPairShiftDisc
import Q484.JointCrystal.ManyPairDyadicReady
import Q484.JointCrystal.ManyPairCompat
import Q484.JointCrystal.ManyPairDirections
import Q484.JointCrystal.ManyPairModeData
import Q484.JointCrystal.ManyPairDyadicPrice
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
theorem manyPairShiftMode {S : Type} [Fintype S] [DecidableEq S] {n d : ℕ}
    (dPhys b₀ : ℕ) (hdPhys : max (2*n+75) (b₀+3) ≤ dPhys)
    (h : Fin d ≃ Q484.CrystalFull.Letter S)
    (u₀ : Q484.CrystalFull.Frame ℂ) (v₀ : S → Q484.CrystalFull.Frame ℂ)
    (hu : u₀.det ≠ 0) (hv : ∀ i, (v₀ i).det ≠ 0)
    {L : Type} [Field L] [NumberField L]
    (E : Option S × Fin 2 → EllipticChart (fun _ : Option S × Fin 2 => Empty))
    (periods : Option S × Fin 2 → FW.Periods)
    (fw : ∀ i, FW.OneVariable (periods i) {0}) (hadd : ∀ i, FW.Addition (periods i) (E i) i {0})
    (data : FW.ManyModeData E (manyPairIndex h) (manyPairPeriod h u₀ v₀) periods (fun _ => {0}))
    (g₂ : Option S × Fin 2 → L) (ii : L)
    (cc p : ℕ) (hn : 1 ≤ n) (hp : 2 ≤ p) (hv₀ : 1 ≤ b₀)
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
    {Ω : Set (Fin d → ℝ)} {η : ℝ} (hη : 0 < η) (hr : (smoothR m ^ ((b₀:ℝ)+1))⁻¹ ≤ η)
    (badGeom chart : Finset (Fin d → ZMod (m^(2*n))))
    (hbadGeom : badGeom.card * ⌊(smoothR m)⌋₊ ^ 40 ≤ Fintype.card (Fin d → ZMod (m^(2*n))))
    (hc : chart.card * ⌊(smoothR m)⌋₊ ^ 40 ≤ Fintype.card (Fin d → ZMod (m^(2*n))))
    (hkeep : ∀ y ∉ chart, ok y)
    (hpoint : ∀ y ∉ badGeom, 3 * η ≤ Metric.infDist (grid y) Ωᶜ)
    (hbox : ∃ δ : ℝ, 0 < δ ∧ ∀ y ∈ Ω, ∀ j, δ ≤ y j ∧ y j ≤ 1 - δ)
    (hb : generatorBalls ((manyPairForms h u₀ v₀).manyChart E) Ω η (smoothR m ^ ((b₀:ℝ)+1))⁻¹ ((2:ℝ)^⌈(smoothR m)^2⌉₊))
    (hv : ∀ g, event g → ∀ y, ok y → 3 * η ≤ Metric.infDist (grid (π g y)) Ωᶜ →
      GridManyValues (orbitEmbedding τ g).toRingHom (V y) (manyPairForms h u₀ v₀) E (fun j => (grid (π g y) j : ℂ))),
    let pt := fun y => point (ok y) (V y)
    (∀ y, ok y → GridManyValues τ.toRingHom (V y) (manyPairForms h u₀ v₀) E (fun j => (grid y j : ℂ))) →
    ManyDyadicGeometry (m := m) (k := 2*n) (manyPairForms h u₀ v₀) E periods (fun _ => {0}) (fun y => ok y.toAdd) p b₀ ((smoothR m^b₀)⁻¹) →
    ∀ (Acoord Bcoord Hcoord : ℝ), 0 ≤ Acoord →
    ChainShiftJetGeometry cc (smoothR m) Acoord Bcoord Hcoord
      (fun y (j : Unit × P (fun _ : Option S × Fin 2 => Empty)) => pt y j.1 j.2 / pt y j.1 (denom (fun _ : Option S × Fin 2 => Empty) j.1)) →
    Acoord ≤ (smoothR m)^132 → Bcoord ≤ (smoothR m)^132 → 0 ≤ Hcoord → Hcoord ≤ (smoothR m)^132 →
    ManyPairCanonicalData h u₀ v₀ (dPhys+8) exponent cc b₀ n₀ D₀ d₁ Q₀ F₀ (Unit × P (fun _ : Option S × Fin 2 => Empty)) m D S₀ ρ event τ ζ := by
  have hP := manyPairPeriod_unit h u₀ v₀ hu hv
  have ht : max ⌈((dPhys+1:ℕ):ℝ)⌉₊ (2*n+66+2) + 1 ≤ dPhys+2 := by
    rw [Nat.ceil_natCast]
    omega
  let Y := fun (_ : Option S × Fin 2) (j : Empty) => (Empty.elim j : L)
  filter_upwards [manyPairShiftDisc dPhys b₀ hdPhys h u₀ v₀ g₂ Y (manyPairUnit h L)
      exponent n₀ D₀ d₁ hQ hF he ram,
    hpPureManyWideDyadicModel E (manyPairIndex h) (manyPairPeriod h u₀ v₀) (fun _ => false)
      (manyPairForms h u₀ v₀) (manyPairUnit h L) (manyBoxBasis h u₀ v₀) (manyPairCompat h u₀ v₀)
      hP (fun _ j => Empty.elim j) periods (fun _ => {0}) fw hadd data g₂ Y ii
      (2*n) p b₀ (dPhys+2) cc ((dPhys+1:ℕ):ℝ) (by omega) hp hv₀ (by omega) ht,
    manyPairDyadicPrice dPhys b₀ cc] with m ready model price
  intro nz F _ _ _ _ _ _ _ hdisc D S₀ ρ τ ζ hζ hi
    h₂ event π grid ok V Ω η hη hr badGeom chart hbadGeom hc hkeep
    hpoint hbox hb hvalG pt hval hgeo
  obtain ⟨_,_,_,hx,hz,htZ,hg⟩ := manyPairDirections h u₀ v₀ hu hv (L:=L) τ E
  obtain ⟨hpack,hpack',hcost,hdel⟩ := price D
  have output := model F τ.toRingHom ζ hζ hi h₂ (fun _ j => Empty.elim j) hx hz htZ hg
    (fun y => ok y.toAdd) (fun y => V y.toAdd) 1 _ _ hpack hpack' hcost hdel (fun y => hval y.toAdd) hgeo
  exact ready hdisc D cc S₀ ρ τ (manyPairForms h u₀ v₀) E ii hi ζ h₂ (fun _ j => Empty.elim j)
    hx hz htZ hg event ok V hη hr badGeom chart hbadGeom hc hkeep hpoint hbox hb hvalG output
#print axioms manyPairShiftMode
end Q484.JointCrystal
