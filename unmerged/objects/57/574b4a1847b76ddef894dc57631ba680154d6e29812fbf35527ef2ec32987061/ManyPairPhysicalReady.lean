import Q484.JointCrystal.ManyPairRegisterBound
import Q484.JointCrystal.ManyPairPhysicalData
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
theorem manyPairPhysicalReady {S : Type} [Fintype S] [DecidableEq S] {n d : ℕ}
    (dPhys b₀ : ℕ) (hdPhys : max (2*n+75) (b₀+3) ≤ dPhys)
    (h : Fin d ≃ Q484.CrystalFull.Letter S)
    (u₀ : Q484.CrystalFull.Frame ℂ) (v₀ : S → Q484.CrystalFull.Frame ℂ) :
    ∀ᶠ m : ℕ in atTop, ∀ [NeZero (m^(2*n))]
    {I L F : Type} {K : I → Type} [Fintype I] [∀ i, Fintype (K i)]
    [Field L] [Field F] [NumberField L] [NumberField F] [Algebra L F] [IsScalarTower ℚ L F]
    [FiniteDimensional L F] [IsGalois L F] [Fintype (F ≃ₐ[L] F)]
    (D exponent cc n₀ D₀ d₁ : ℕ) {Q₀ F₀ : ℝ}
    (hQ : 1 ≤ Q₀) (hF : 0 ≤ F₀)
    (S₀ : AddSubgroup ((Fin (2*n) → Q484.CrystalFull.Letter S) → ZMod (m^(2*n))))
    (ρ : (F ≃ₐ[L] F) →* CoordinateAut (Q484.CrystalFull.Letter S) (m^(2*n)))
     (τ : F →ₐ[ℚ] ℂ) (g₂ : I → L) (Y : ∀ i, K i → L) (a : Fin d → Frame K L)
    (A : FrameForms K d) (E : I → EllipticChart K),
    let M := manyBoxBasis h u₀ v₀
    ∀
    (ii : L)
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
    ∃ (q : ((Fin (2*n) × Fin ⌈Q484.Scales.X m^3⌉₊) × BoundedFrequency d m) → MvPolynomial (Unit × P K) L)
      (bits : ℕ),
    (∀ u, (q u).totalDegree ≤ degree) ∧
    (∀ u (ψ : L →+* ℂ) j, ‖ψ ((q u).coeff j)‖ ≤ bound * Real.exp (F₀ * precision 0 m D) + 2) ∧
    (∀ u j, ∃ a b : ℤ, (2:L)^bits * (q u).coeff j = (a:L) + (b:L)*ii) ∧
    (bits:ℝ) * Real.log 2 ≤ (m:ℝ)*(smoothR m)^(dPhys+9) ∧
    let raw : ((Fin (2*n) × Fin ⌈Q484.Scales.X m^3⌉₊) × BoundedFrequency d m) → Matrix
      (JetIndex d J × Multiplicative (Fin d → ZMod (m^(2*n)))) (JetIndex d J × Multiplicative (Fin d → ZMod (m^(2*n)))) F := fun u : (Fin (2*n) × Fin ⌈Q484.Scales.X m^3⌉₊) × BoundedFrequency d m => productJet J (fun y : Multiplicative (Fin d → ZMod (m^(2*n))) => jetAtPoint (denom K) W q (pt y.toAdd) u)
    CurveShiftInput (F:=F) (D:=JetIndex d J) (I:=Fin d → ZMod (m^(2*n)))
      (S:=(Fin (2*n) × Fin ⌈Q484.Scales.X m^3⌉₊) × BoundedFrequency d m) m exponent cc (smoothR m) raw →
    ManyPairCanonicalData h u₀ v₀ (dPhys+8) exponent cc b₀ n₀ D₀ d₁ Q₀ F₀ (Unit × P K) m D S₀ ρ event τ ζ := by
  have hb : max (b₀+3) (max (dPhys+1) (2*n+66+2) + 1) = dPhys+2 := by omega
  have hbox : max (2*n+75) (dPhys+2+6) = dPhys+8 := by omega
  filter_upwards [manyPairRegisterBound dPhys b₀ hdPhys h u₀ v₀] with m hreg
  obtain ⟨hd,hm,hrm,B,reg,hM⟩ := hreg
  intro nz I L F K _ _ _ _ _ _ _ _ _ _ _ D exponent cc n₀ D₀ d₁ Q₀ F₀ hQ hF
    S₀ ρ τ g₂ Y a A E M₀ ii ζ
  have data := manyPairPhysicalData (n:=n) (m:=m) (K:=K) (F:=F) (L:=L)
    D dPhys exponent cc b₀ n₀ D₀ d₁ hQ hF hd hm hrm hdPhys reg h u₀ v₀ S₀ ρ τ g₂ Y a A E ii ζ hM
  simp only [hb,hbox] at data
  exact data
#print axioms manyPairPhysicalReady
end Q484.JointCrystal
