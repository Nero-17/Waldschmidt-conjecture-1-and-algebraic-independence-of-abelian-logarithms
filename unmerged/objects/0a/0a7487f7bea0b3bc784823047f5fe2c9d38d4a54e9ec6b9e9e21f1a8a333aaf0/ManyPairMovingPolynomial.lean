import Q484.JointCrystal.ManyPairPureReady
import Q484.JointCrystal.ManyPairMovingLong
import Q484.JointCrystal.ManyPairCompat
import Q484.JointCrystal.ManyPairDirections
import Q484.JointCrystal.ManyPairModeData
import Q484.JointCrystal.ManyPairDyadicPrice
open Filter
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

open Q484.CrystalFull
def ManyPairMovingWitness {S : Type} [Fintype S] [DecidableEq S] {d : ℕ}
    {L F U : Type} [Field L] [CharZero L] [Field F] [Algebra L F]
    (h : Fin d ≃ Letter S) (g₂ : Option S × Fin 2 → L)
    (q : U → MvPolynomial (Unit × P (fun _ : Option S × Fin 2 => Empty)) L) : Prop :=
  ∀ {K : Type} [NormedField K] [CharZero K] (σ : F →+* K)
    (A : Option S → Polynomial L) (t : L), (∀ i, g₂ i = (A i.1).eval t) →
    ∀ {R : Type} [CommRing R] (e : PowerSeries R →+* K)
    (a₁ a₃ b₂ : Option S → PowerSeries R) (x y b : Option S × Fin 2 → PowerSeries R)
    {ok : Prop} (a : Values (F:=F) (fun _ : Option S × Fin 2 => Empty)),
    ok → a.X = 0 →
    (∀ j, σ (a.W j) = e (x j) + e (b₂ j.1)/12) →
    (∀ j, σ (a.W' j) = 2*e (y j) + e (a₁ j.1)*e (x j) + e (a₃ j.1)) →
    (∀ j, σ (a.B j) = e (b j) + e (a₁ j.1)/2) →
    ∀ (u : U) (k : Fin d → ℕ),
    let φ := σ.comp (algebraMap L F)
    σ (Q484.HeightFull.jetAtPoint (denom (fun _ : Option S × Fin 2 => Empty))
      (fun l => frameManyW g₂ (fun _ j => Empty.elim j) (manyPairUnit h L l))
      q (point ok a) u k) =
      MvPowerSeries.coeff (Finsupp.equivFunOnFinite.symm k)
        (aeval (jetPointFamily (jetManyLongAt Prod.fst e a₁ a₃ b₂ x y b)
          (fun j => φ ((A j.1).eval t) / 2) (manyPairUnitAxis h))
            (MvPolynomial.map φ (manyPairJetSource (q u))))

theorem manyPairMovingWitness {S : Type} [Fintype S] [DecidableEq S] {d : ℕ}
    {L F U : Type} [Field L] [CharZero L] [Field F] [Algebra L F]
    (h : Fin d ≃ Letter S) (g₂ : Option S × Fin 2 → L)
    (q : U → MvPolynomial (Unit × P (fun _ : Option S × Fin 2 => Empty)) L) :
    ManyPairMovingWitness (F:=F) h g₂ q := by
  intro K _ _ σ A t hg
  rw [funext hg]
  intro R _ e a₁ a₃ b₂ x y b ok a ho ha hx hy hb u k
  exact manyPairMovingLong h σ A t q e a₁ a₃ b₂ x y b a ho ha hx hy hb u k

theorem manyPairMovingPolynomial {S : Type} [Fintype S] [DecidableEq S] {n d : ℕ}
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
    (cc p : ℕ) (hn : 1 ≤ n) (hp : 2 ≤ p) (hv₀ : 1 ≤ b₀) :
    ∀ᶠ m : ℕ in atTop, ∀ [NeZero (m^(2*n))]
    {F : Type} [Field F] [NumberField F] [Algebra L F] [IsScalarTower ℚ L F]
    [FiniteDimensional L F] [IsGalois L F] [Fintype (F ≃ₐ[L] F)]
    (D exponent n₀ D₀ d₁ : ℕ) {Q₀ F₀ : ℝ}
    (hQ : 1 ≤ Q₀) (hF : 0 ≤ F₀)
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
    let W := fun i => frameManyW g₂ (fun (_ : Option S × Fin 2) (j : Empty) => (Empty.elim j : L)) ((manyPairUnit h L) i)
    let pt := fun y => point (ok y) (V y)
    let J := wideJet (2*n) m
    let cut := ⌈precision 0 m D * (smoothR m) ^ ((dPhys+9:ℕ):ℝ)⌉₊
    let degree := ((n₀+1) * (D₀+d₁+2) + 2) * (cut+1)
    let bound := Real.exp (((↑(n₀+1 : ℕ) : ℝ) * (3 + Real.log Q₀) + 2) * cut)
    (∀ y, ok y → GridManyValues τ.toRingHom (V y) (manyPairForms h u₀ v₀) E (fun j => (grid y j : ℂ))) →
    ManyDyadicGeometry (m := m) (k := 2*n) (manyPairForms h u₀ v₀) E periods (fun _ => {0}) (fun y => ok y.toAdd) p b₀ ((smoothR m^b₀)⁻¹) →
    ∃ (q : ((Fin (2*n) × Fin ⌈Q484.Scales.X m^3⌉₊) × BoundedFrequency d m) → MvPolynomial (Unit × P (fun _ : Option S × Fin 2 => Empty)) L)
      (bits : ℕ),
    (∀ u, (q u).totalDegree ≤ degree) ∧
    (∀ u (ψ : L →+* ℂ) j, ‖ψ ((q u).coeff j)‖ ≤ bound * Real.exp (F₀ * precision 0 m D) + 2) ∧
    (∀ u j, ∃ a b : ℤ, (2:L)^bits * (q u).coeff j = (a:L) + (b:L)*ii) ∧
    (bits:ℝ) * Real.log 2 ≤ (m:ℝ)*(smoothR m)^(dPhys+9) ∧
    ManyPairMovingWitness (F:=F) h g₂ q ∧
    let raw : ((Fin (2*n) × Fin ⌈Q484.Scales.X m^3⌉₊) × BoundedFrequency d m) → Matrix
      (JetIndex d J × Multiplicative (Fin d → ZMod (m^(2*n)))) (JetIndex d J × Multiplicative (Fin d → ZMod (m^(2*n)))) F := fun u : (Fin (2*n) × Fin ⌈Q484.Scales.X m^3⌉₊) × BoundedFrequency d m => productJet J (fun y : Multiplicative (Fin d → ZMod (m^(2*n))) => Q484.HeightFull.jetAtPoint (denom (fun _ : Option S × Fin 2 => Empty)) W q (pt y.toAdd) u)
    CurveShiftInput (F:=F) (D:=JetIndex d J) (I:=Fin d → ZMod (m^(2*n)))
      (S:=(Fin (2*n) × Fin ⌈Q484.Scales.X m^3⌉₊) × BoundedFrequency d m) m exponent cc (smoothR m) raw →
    ManyPairCanonicalData h u₀ v₀ (dPhys+8) exponent cc b₀ n₀ D₀ d₁ Q₀ F₀ (Unit × P (fun _ : Option S × Fin 2 => Empty)) m D S₀ ρ event τ ζ := by

  filter_upwards [manyPairPureReady (n:=n) dPhys b₀ hdPhys h u₀ v₀ hu hv E periods fw hadd
    data g₂ ii cc p hn hp hv₀] with m ready
  intro nz F _ _ _ _ _ _ _ D exponent n₀ D₀ d₁ Q₀ F₀ hQ hF S₀ ρ τ ζ hζ hi
    h₂ event π grid ok V Ω η hη hr badGeom chart hbadGeom hc hkeep
    hpoint hbox hb hvalG W pt J cut degree bound hval hgeo
  obtain ⟨q,bits,hd,ha,hden,hbits,finish⟩ := ready D exponent n₀ D₀ d₁ hQ hF S₀ ρ τ ζ hζ hi
    h₂ event ok V hη hr badGeom chart hbadGeom hc hkeep hpoint hbox hb hvalG hval hgeo
  exact ⟨q,bits,hd,ha,hden,hbits,manyPairMovingWitness h g₂ q,finish⟩
#print axioms manyPairMovingPolynomial
end Q484.JointCrystal

