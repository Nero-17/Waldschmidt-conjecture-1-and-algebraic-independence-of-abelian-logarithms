import Q484.JointCrystal.ManyPairPhysicalReady
import Q484.JointCrystal.ManyPairShiftJet
open Filter
open Q484.PositiveSection Q484.ChartPhysical Q484.Scales Q484.CompareFull Q484.MovingCompare Q484.QuantTheta
namespace Q484.JointCrystal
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
theorem manyPairShiftGeometry {S : Type} [Fintype S] [DecidableEq S] {n d : ℕ}
    (dPhys b₀ : ℕ) (hdPhys : max (2*n+75) (b₀+3) ≤ dPhys)
    (h : Fin d ≃ Q484.CrystalFull.Letter S)
    (u₀ : Q484.CrystalFull.Frame ℂ) (v₀ : S → Q484.CrystalFull.Frame ℂ) :
    ∀ {I L : Type} {K : I → Type} [Fintype I] [∀ i, Fintype (K i)]
    [Field L] [NumberField L]
    (g₂ : I → L) (Y : ∀ i, K i → L) (a : Fin d → Frame K L),
    ∃ (eW : ℕ) (GW : ℝ), 0 ≤ GW ∧
    ∀ᶠ m : ℕ in atTop, ∀ [NeZero (m^(2*n))] {F : Type} [Field F] [NumberField F] [Algebra L F] [IsScalarTower ℚ L F]
    [FiniteDimensional L F] [IsGalois L F] [Fintype (F ≃ₐ[L] F)]
    (D exponent cc n₀ D₀ d₁ : ℕ) {Q₀ F₀ : ℝ}
    (hQ : 1 ≤ Q₀) (hF : 0 ≤ F₀)
    (S₀ : AddSubgroup ((Fin (2*n) → Q484.CrystalFull.Letter S) → ZMod (m^(2*n))))
    (ρ : (F ≃ₐ[L] F) →* CoordinateAut (Q484.CrystalFull.Letter S) (m^(2*n)))
     (τ : F →ₐ[ℚ] ℂ)
    (A : FrameForms K d) (E : I → EllipticChart K),
    let M := manyBoxBasis h u₀ v₀
    ∀
    (ii : L) (hii : τ (algebraMap L F ii) = Complex.I)
    (ζ : F)
    (h₂ :  ∀ i, τ (algebraMap L F (g₂ i)) = (E i).g₂)
    (hY : ∀ i j, τ (algebraMap L F (Y i j)) = (E i).Y ((E i).q i j))
    (hx : ∀ l, A.x (symbolDirections M l) = τ (algebraMap L F (a l).scalar))
    (hz : ∀ i l, A.z i (symbolDirections M l) = τ (algebraMap L F ((a l).z i)))
    (ht : ∀ i l, A.t i (symbolDirections M l) = τ (algebraMap L F ((a l).t i)))
    (hg : ∀ i j l, A.γ i j (symbolDirections M l) =
      τ (algebraMap L F ((a l).alpha i j)) - (E i).ζ ((E i).q i j) * τ (algebraMap L F ((a l).z i)) +
        (E i).q i j * τ (algebraMap L F ((a l).t i)))
    (event : (F ≃ₐ[L] F) → Prop),
    let π := fun g => (curveBoxTransport (manyNodeBoxMatrix (m^(2*n)) h (ρ g)).val (manyNodeBoxMatrix (m^(2*n)) h (ρ g)).isUnit).toEquiv
    let grid := fun y => Q484.FourierCut.gridPoint (torsionEquiv d (m^(2*n)) y)
    ∀
    (ok : (Fin d → ZMod (m^(2*n))) → Prop) (V : (Fin d → ZMod (m^(2*n))) → Values (F:=F) K)
    {Ω : Set (Fin d → ℝ)} {η : ℝ} (hη : 0 < η) (hr : (smoothR m ^ ((b₀:ℝ)+1))⁻¹ ≤ η)
    (badGeom chart : Finset (Fin d → ZMod (m^(2*n))))
    (hbadGeom : badGeom.card * ⌊(smoothR m)⌋₊ ^ 40 ≤ Fintype.card (Fin d → ZMod (m^(2*n))))
    (hc : chart.card * ⌊(smoothR m)⌋₊ ^ 40 ≤ Fintype.card (Fin d → ZMod (m^(2*n))))
    (hkeep : ∀ y ∉ chart, ok y)
    (hpoint : ∀ y ∉ badGeom, 3 * η ≤ Metric.infDist (grid y) Ωᶜ)
    (hbox : ∃ δ : ℝ, 0 < δ ∧ ∀ y ∈ Ω, ∀ j, δ ≤ y j ∧ y j ≤ 1 - δ)
    (hb : generatorBalls (A.manyChart E) Ω η (smoothR m ^ ((b₀:ℝ)+1))⁻¹ ((2:ℝ)^⌈(smoothR m)^2⌉₊))
    (hv : ∀ g, event g → ∀ y, ok y → 3 * η ≤ Metric.infDist (grid (π g y)) Ωᶜ →
      GridManyValues (orbitEmbedding τ g).toRingHom (V y) A E (fun j => (grid (π g y) j : ℂ))),
    let W := fun i => frameManyW g₂ Y (a i)
    let pt := fun y => point (ok y) (V y)
    let J := wideJet (2*n) m
    let cut := ⌈precision 0 m D * (smoothR m) ^ ((dPhys+9:ℕ):ℝ)⌉₊
    let degree := ((n₀+1) * (D₀+d₁+2) + 2) * (cut+1)
    let bound := Real.exp (((↑(n₀+1 : ℕ) : ℝ) * (3 + Real.log Q₀) + 2) * cut)
    ∀ {Cdel pack C₀ : ℝ},
    WideDyadicOutput (m:=m) τ.toRingHom ζ ii W (fun _ : Fin (2*n) => M)
      (fun y => pt y.toAdd) (dPhys+9) cc ((dPhys+1:ℕ):ℝ) Cdel pack C₀ →
    ∀ (Acoord Bcoord Hcoord : ℝ), 0 ≤ Acoord →
    ChainShiftJetGeometry cc (smoothR m) Acoord Bcoord Hcoord
      (fun y (j : Unit × P K) => pt y j.1 j.2 / pt y j.1 (denom K j.1)) →
    let priceQ := Real.log (max 1 (bound * Real.exp (F₀ * precision 0 m D) + 2)) + (m:ℝ)*(smoothR m)^(dPhys+9)
    let priceM := zeroWordHeight (Unit × P K) d J degree eW priceQ GW
    let Djet := degree + J*eW
    let Ljet := Real.log (((Djet : ℝ)+1)^Fintype.card (Unit × P K))
    let row := priceM + Hcoord*Djet + Ljet
    let cap := (max 0 priceM + Acoord*Djet + Ljet) / Real.log 2
    let budget := (priceM + (Bcoord+Acoord)*Djet + Ljet) / Real.log 2
    ∀ bits : ℕ, 0 ≤ row →
    Q484.Local.ballThreshold F + (⌈(smoothR m)^31⌉₊^2:ℕ)*row ≤ bits * Real.log 2 →
    cap ≤ m*(smoothR m)^(exponent+72) → (bits:ℝ) ≤ m*(smoothR m)^(exponent+72) →
    budget ≤ m*(smoothR m)^(exponent+72) →
    ManyPairCanonicalData h u₀ v₀ (dPhys+8) exponent cc b₀ n₀ D₀ d₁ Q₀ F₀ (Unit × P K) m D S₀ ρ event τ ζ := by
  intro I L K _ _ _ _ g₂ Y a
  obtain ⟨eW,GW,hGW,shift⟩ := manyPairShiftJet (denom K) (fun i => frameManyW g₂ Y (a i))
  refine ⟨eW,GW,hGW,?_⟩
  filter_upwards [manyPairPhysicalReady dPhys b₀ hdPhys h u₀ v₀] with m run
  intro nz F _ _ _ _ _ _ _ D exponent cc n₀ D₀ d₁ Q₀ F₀ hQ hF S₀ ρ τ A E M ii hii ζ h₂ hY hx hz ht hg
    event π grid ok V Ω η hη hr badGeom chart hbadGeom hc hkeep hpoint hbox hb hv W pt J cut degree bound
    Cdel pack C₀ output Acoord Bcoord Hcoord hA geo priceQ priceM Djet Ljet row cap budget bits hrow hbits hcap hbit hbudget
  obtain ⟨q,den,hdeg,hcoeff,hden,hsize,deliver⟩ := run (F:=F) (K:=K) D exponent cc n₀ D₀ d₁ hQ hF
    S₀ ρ τ g₂ Y a A E ii ζ h₂ hY hx hz ht hg event ok V hη hr badGeom chart hbadGeom hc hkeep hpoint hbox hb hv
    (Cdel:=Cdel) (pack:=pack) (C₀:=C₀) output
  obtain ⟨input⟩ := shift (F:=F) (τ.toRingHom.comp (algebraMap L F)) ii hii pt n m exponent cc J degree
    (smoothR m) (bound * Real.exp (F₀ * precision 0 m D) + 2) ((m:ℝ)*(smoothR m)^(dPhys+9))
    Acoord Bcoord Hcoord hA geo bits hrow hbits hcap hbit hbudget q den hdeg hcoeff hden hsize
  exact deliver input
#print axioms manyPairShiftGeometry
end Q484.JointCrystal
