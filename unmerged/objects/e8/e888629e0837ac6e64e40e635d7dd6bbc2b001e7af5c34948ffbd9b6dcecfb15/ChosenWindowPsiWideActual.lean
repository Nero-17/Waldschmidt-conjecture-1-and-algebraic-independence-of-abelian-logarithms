import Q484.HeightFull.ChosenManyPsiReindex
import Q484.HeightFull.ChosenManyPsiRename
import Q484.HeightFull.ChosenManyPsiDyadicStage
import Q484.SingleCrystal.ChainWideDyadicOutput
import Q484.HeightDisk.LongWExists
import Q484.HeightDisk.FormalFlowExists
namespace Q484.Height
open Q484.QuantTheta Q484.Mixed Q484.CompareFull Q484.Main Q484.Arch Q484.Smooth Q484.Readout Q484.FourierCut Q484.ChartPhysical
open Q484.HeightFull MvPolynomial Filter Topology
open scoped Classical Matrix
set_option maxHeartbeats 4600000
set_option maxRecDepth 8192
set_option backward.isDefEq.respectTransparency false
open Q484.Scales MarkedProjection ComplexFactor
open Q484.HeightDisk Q484.HeightGrid Q484.Signed.Direct NumberField
variable {I K F : Type} [Fintype I] {J₀ : I ⊕ (Bool × Fin 2) → Type} [∀ i, Fintype (J₀ i)]
  [Field K] [NumberField K] [Field F] [Algebra K F] {d k m : ℕ} [NeZero (m^k)]
local notation "G" => Multiplicative (Fin d → ZMod (m^k))
local notation "A₀" => JetIndex d ((wideJet k m)) × G
local notation "R₀" => Fin k × Fin ⌈(Q484.Scales.X m)^3⌉₊
local notation "U" => (Fin k × Fin ⌈(Q484.Scales.X m)^3⌉₊) × BoundedFrequency d m


def PsiWindowWideDyadicOutput (u : I → PowerSeries ℚ) (g₂ : I → ℚ) (n₀ b cut : ℕ) (A : ℝ) (τ : F →+* ℂ) (ζ : F) (imag : K)
    (W : Fin d → Unit × P J₀ → MvPolynomial (Unit × P J₀) K)
    (M : Fin k → Matrix (Fin d) (Fin d) ℂ) (point : G → Unit → P J₀ → F)
    (w c : ℕ) (T C pack C₀ : ℝ) : Prop :=
    ∃ (q : U → MvPolynomial (Unit × P J₀) K) (degQ bitsQ : ℕ) (H : ℝ) (deleted ℓ : ℕ),
    (let den := Ideal.span {((2:𝓞 K)^bitsQ)} * Ideal.span {((24^cut*(2*cut).factorial^3:ℕ):𝓞 K)}
     (cut:ℝ) ≤ A*smoothR m^2 ∧ den ≠ ⊥ ∧ normalizedLogNorm den ≤ A*smoothR m^(b+8) ∧
     ∀ {J : Type} (row col : J → I) (e : Sigma (J₀ ∘ (psiAxisEquiv I).symm) ≃ J) (a : U) (h : ℕ), h ≤ cut →
       ∀ t : MarkParam I J →₀ ℕ,
       let z := chosenTotalCoeff (psiManyChartSeries (fun i => algebraMap ℚ K (g₂ i)) n₀ row col
         (fun i => PowerSeries.map (algebraMap ℚ K) (u i)) e (MvPolynomial.rename (psiPReindex J₀) (q a))) h t
       gridIdealClear den z ∧ (z.totalDegree:ℝ) ≤ A*smoothR m^(b+8) ∧
       ∀ φ : K →+* ℂ, simplexMass (MvPolynomial.map φ z) ≤ Real.exp (A*smoothR m^(b+14))) ∧
    deleted = hpDeleted d (m^k) (wideJet k m) (smoothR m) ∧
    0 ≤ H ∧ (∀ u, (q u).totalDegree ≤ degQ) ∧
    (∀ u j, ∃ a b : ℤ, (2:K)^bitsQ * (q u).coeff j = (a:K) + (b:K)*imag) ∧
    (∀ (ψ : K →+* ℂ) u j, ‖ψ ((q u).coeff j)‖ ≤ Real.exp H) ∧
    (degQ:ℝ) ≤ (m:ℝ)*smoothR m^w ∧ H + bitsQ * Real.log 2 ≤ (m:ℝ)*smoothR m^w ∧
    (deleted:ℝ) + (Fintype.card A₀:ℝ) * (2 * ((c+2:ℕ):ℝ)) / (smoothR m)^31 ≤
      C*((smoothR m)^30)⁻¹*Fintype.card A₀ ∧
    ℓ ≤ m^2 ∧ 0 < ℓ ∧ 1 ≤ smoothR m ∧ ℓ*⌊smoothR m⌋₊^40 ≤ m^k ∧
    ((3*(ℓ*⌊smoothR m⌋₊^40):ℕ):ℝ) ≤ pack*(smoothR m)^C₀ ∧
    let denom := MarkedProjection.denom J₀
    let R := ⌊smoothR m⌋₊
    let Δ := (2:ℝ)^(-((m:ℝ)*(smoothR m)^T))
    let localErr := (2:ℝ)^(-(pack*(smoothR m)^(2:ℝ)))
    let localMass := (2:ℝ)^(pack*(smoothR m)^C₀)
    let J := (wideJet k m)
    let a := fun (u : U) (x : Fin d → ZMod (m^k)) => jetAtPoint denom W q (point (.ofAdd x)) u
    (∀ (χ : G → G →* Fˣ), (∀ x y, (χ x y : F) = ζ ^ (dotProduct x.toAdd y.toAdd).val) →
      ∀ (r : R₀) (w : BoundedFrequency d m),
      ∃ L E : Matrix A₀ A₀ ℂ, (productJet J (fun x : G => a (r,w) x.toAdd)).map τ =
        frequencyIdeal τ (fun _ => χ) divisionQ divisionQ_bijective
          (fun t => M t.1) J r w + L + E ∧
        L.rank ≤ deleted ∧ ∀ i j, ‖E i j‖ ≤ Δ) ∧
    ∀ (r : R₀) (w : BoundedFrequency d m),
      ∃ (pol : (Fin d → ℕ) → MvPolynomial (Unit × P J₀) K)
        (chart cut : Finset G) (Ω' : Set (Fin d → ℝ)) (η' : ℝ) (H' bits' : ℕ)
        (f : (Fin d → ℂ) → ℂ),
      chart.card * R^40 ≤ Fintype.card G ∧ cut.card * R^40 ≤ Fintype.card G ∧
      retainedJets Ω' η' ℓ H' bits' J (symbolDirections (M r.1)) f ∧
      (Fintype.card (A₀):ℝ)*(1/2:ℝ)^bits' ≤ localErr ∧
      (2*(m:ℝ)^2+1)^d * 2^H' ≤ localMass ∧
      (∀ x ∉ cut, 3 * η' ≤ Metric.infDist (Q484.FourierCut.gridPoint (residuePoint x.toAdd)) Ω'ᶜ) ∧
      (∀ x ∉ chart, ∀ t, point x t (denom t) ≠ 0) ∧
      (∀ x, (∀ t, point x t (denom t) ≠ 0) → ∀ i : Fin d → ℕ, (∑ j, i j) ≤ J →
        a (r,w) x.toAdd i = orbitBaseJet denom (point x) (pol i)) ∧
      ∀ x, (∀ t, point x t (denom t) ≠ 0) →
        3 * η' ≤ Metric.infDist (Q484.FourierCut.gridPoint (residuePoint x.toAdd)) Ω'ᶜ →
        ∀ i : Fin d → ℕ, (∑ j, i j) ≤ J →
          τ (a (r,w) x.toAdd i) = holoMultiDeriv (symbolDirections (M r.1)) i f
            (fun j => (Q484.FourierCut.gridPoint (residuePoint x.toAdd) j : ℂ)) / ∏ j, ((i j).factorial : ℂ)


theorem psiWindowWideDyadicOutput {seq Δ : ℕ → ℕ} (E : I → WeierstrassCurve ℚ)
    (h1 : ∀ i, IsIntegral ℤ (E i).a₁) (h2 : ∀ i, IsIntegral ℤ (E i).a₂) (h3 : ∀ i, IsIntegral ℤ (E i).a₃)
    (h4 : ∀ i, IsIntegral ℤ (E i).a₄) (h6 : ∀ i, IsIntegral ℤ (E i).a₆)
    (n₀ : ℕ) (scale : PaperScale seq Δ) {α C₁ : ℝ} (hα : 0 ≤ α) (hc : 1 ≤ C₁)
    (b : ℕ) (J₀ : I ⊕ (Bool × Fin 2) → Type) [∀ i, Fintype (J₀ i)] :
    ∃ W₀ T₀ : I → PowerSeries ℚ, (∀ i, LongWEquation (E i) (W₀ i)) ∧
    (∀ i, PowerSeries.derivative (PowerSeries.X*T₀ i) = PowerSeries.subst (PowerSeries.X*T₀ i) (longField (E i) (W₀ i))) ∧
    ∀ᶠ i in atTop,
    let m := seq i
    let A := precision α m (Δ i)
    ∀ {K F : Type} [Field K] [NumberField K] [Field F] [Algebra K F]
    {d k : ℕ} [NeZero (m^k)] (τ : F →+* ℂ) (ζ : F) (imag : K)
    (W : Fin d → Unit × P J₀ → MvPolynomial (Unit × P J₀) K)
    (M : Fin k → Matrix (Fin d) (Fin d) ℂ)
    (point : Multiplicative (Fin d → ZMod (m^k)) → Unit → P J₀ → F)
    (c : ℕ) (T C pack C₀ : ℝ), τ (algebraMap K F imag) = Complex.I →
    WideDyadicOutput τ ζ imag W M point (b+7) c T C pack C₀ →
    PsiWindowWideDyadicOutput (fun i => scalarSeries (longX (W₀ i)⁻¹ (T₀ i) (E i).b₂)) (fun i => (E i).c₄/12) n₀ b ⌈C₁*A⌉₊ A
      τ ζ imag W M point (b+7) c T C pack C₀ := by
  choose W₀ hw using fun i => (longW_existsUnique (E i)).exists
  choose T₀ ht using fun i => formalFlowExists (longField (E i) (W₀ i))
  refine ⟨W₀,T₀,hw,ht,?_⟩
  letI : ∀ i, Fintype ((J₀ ∘ (psiAxisEquiv I).symm) i) := fun i => inferInstanceAs (Fintype (J₀ ((psiAxisEquiv I).symm i)))
  filter_upwards [psiManyDyadicStage E W₀ T₀ h1 h2 h3 h4 h6 hw ht n₀ scale hα hc b (J₀ ∘ (psiAxisEquiv I).symm)]
    with i prices
  intro m A K F _ _ _ _ d k _ τ ζ imag W M point c T C pack C₀ hi orig
  obtain ⟨q,D,bits,H,deleted,ℓ,hdel,hH,hdeg,hdy,ha,hD,hG,rest⟩ := orig
  obtain ⟨hd',hy',ha'⟩ := psiRenameDyadic (psiPReindex J₀) imag q hdeg hdy ha
  exact ⟨q,D,bits,H,deleted,ℓ,prices (τ.comp (algebraMap K F)) imag hi (fun a => MvPolynomial.rename (psiPReindex J₀) (q a)) D bits H
    hH hd' hy' ha' hD hG,hdel,hH,hdeg,hdy,ha,hD,hG,rest⟩

#print axioms psiWindowWideDyadicOutput
end Q484.Height
