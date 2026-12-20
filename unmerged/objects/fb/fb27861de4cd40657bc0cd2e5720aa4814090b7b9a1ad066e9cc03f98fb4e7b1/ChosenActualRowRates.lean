import Q484.HeightFull.ChosenStageSingleRows
import Q484.HeightFull.RankStopActualBudget
namespace Q484.Signed.Direct
open Q484.HeightGrid
open Q484.Local Q484.Smooth Q484.Mixed NumberField IsDedekindDomain Q484.Division
open Q484.Crystal Q484.Readout MvPolynomial Q484.Upper Q484.Height Q484.Height.MarkedProjection
open scoped NumberField Classical
set_option maxHeartbeats 5000000
set_option maxRecDepth 6000
variable {I₀ K Base : Type} [Fintype I₀] [LinearOrder I₀]
    [Field K] [NumberField K] [Field Base] [NumberField Base]
    [Fintype (Col I₀ (PairIndex I₀))] [DecidableEq (Col I₀ (PairIndex I₀))]
    {d : ℕ}
local notation "ρ" => ChosenGenerator I₀ (PairIndex I₀)


open Q484.Scales Filter Q484.HeightDisk Q484.TraceNext Q484.CompareFull Q484.Corners Q484.Compression Q484.General Q484.Tensor Q484.Spectral Q484.MovingCompare Q484.Criterion
open Q484.CompareFull.Split
theorem chosenActualRowRates [Nonempty (MarkParam I₀ (PairIndex I₀))] (e : Fin d ≃ Col I₀ (PairIndex I₀)) (row col : PairIndex I₀ → I₀)
    (q : ℕ) [Fact q.Prime] (place : Ideal (𝓞 Base)) [place.IsMaximal]
    [place.LiesOver (Ideal.span {(q : ℤ)})] (E : WeierstrassCurve ℚ) (W T : PowerSeries ℚ)
    (h1 : IsIntegral ℤ E.a₁) (h2 : IsIntegral ℤ E.a₂) (h3 : IsIntegral ℤ E.a₃)
    (h4 : IsIntegral ℤ E.a₄) (h6 : IsIntegral ℤ E.a₆)
    (hw : LongWEquation E W) (hflow : PowerSeries.derivative (PowerSeries.X*T) = PowerSeries.subst (PowerSeries.X*T) (longField E W))
 (n₀ : ℕ) (L : PsiAxis I₀ → Type) [∀ i, Fintype (L i)] (χ : Sigma L ≃ PairIndex I₀) (z₀ : I₀ → ℚ)
    (r b : ℕ) (hr : 1 ≤ r) (hdim : 1 ≤ d)
    {seq Δ : ℕ → ℕ} (scale : PaperScale seq Δ) (eF : ℕ) (BF : ℝ) {α C₁ : ℝ} (hα : 0 ≤ α) (hc : 1 ≤ C₁) (a₀ : ℕ) (hα₁ : α ≤ exponent d (2*r)) :
    let ξ := scalarSeries (longX W⁻¹ T E.b₂)

    ∀ᶠ i in atTop, let m := seq i
    let R := smoothR m
    let pack := precision α m (Δ i)
    let cut := ⌈C₁*pack⌉₊
    let A := pack*R^(b+14)
    let N := m^(2*r)
    ∀ [NeZero N] {B₀ : Type} [AddCommGroup B₀] [Fintype (BoundedFrequency d m)] (F : Type) [Field F] [NumberField F] [Algebra Base F]
      (β : killedBy N B₀ ≃+ ZMod N × ZMod N) (coord : B₀ → Fin 3 → F) (root : ZMod N → F),
    let x := fun y : Fin d → ZMod N => chosenGeneratorPoint e β coord root (Multiplicative.ofAdd y)
    let W := chosenGeneratorField (I:=I₀) (J:=PairIndex I₀) (n₀:F) (algebraMap ℚ F (E.c₄/12))
    ∀ (p : BoundedFrequency d m → MvPolynomial (Unit × P L) F),
    let U := fun u => psiChartSeries (algebraMap ℚ F (E.c₄/12)) n₀ row col
      (PowerSeries.map (algebraMap ℚ F) ξ) χ (p u)
    let terms := fun u => chosenTotalTerms (U u)
    let coeffs := fun u => chosenTotalCoeff (U u)
    let index := fun (_ : BoundedFrequency d m) => @chosenTotalIndex (MarkParam I₀ (PairIndex I₀)) _
    ∀ (J bits : ℕ) (M : ℝ),
    let z := fun i => algebraMap ℚ F (z₀ i)
    let poly := fun u y k => jetCut
      ((chosenPsiSeries e row col W (x y) (terms u) (coeffs u) (index u) k).layer z) cut

    let price := A*R^(b+11)*R^70
    ∀ (φ₀ : F →+* ℂ) (ii : F), φ₀ ii = Complex.I →
    ∀ (D : ℕ) (G : ℝ), 0 ≤ G → (∀ a, (p a).totalDegree ≤ D) →
    (∀ a j, ∃ x y : ℤ, (2:F)^bits * (p a).coeff j = (x:F)+(y:F)*ii) →
    (∀ (ψ : F →+* ℂ) a j, ‖ψ ((p a).coeff j)‖ ≤ Real.exp G) →
    (D:ℝ) ≤ (m:ℝ)*R^(b+7) → G+bits*Real.log 2 ≤ (m:ℝ)*R^(b+7) →
    (∀ t, root t ^ N = 1) →
    (∀ P, N • P = 0 → ∀ j, IsIntegral ℤ (((12*N^4:ℕ):F)*coord P j)) →
    (∀ (σ : F →+* ℂ) P, N • P = 0 → ∀ j, ‖σ (coord P j)‖ ≤ Real.exp M) →
    (J:ℝ) ≤ A → 0 ≤ M → M ≤ R^(b+2) →
    (Module.finrank ℚ F : ℝ) + Q484.Division.rootDiscr F ≤ BF*(m:ℝ)^eF →
    ∀ [Nonempty (↥(primesOverFinset place (𝓞 F)))] [Nonempty (JetIndex d J)]
      (c : ℕ) (gen : (Fin d → ZMod N) → (Unit × P L) → (Fin d → ℕ) → F),
    let values := fun u y k => letterCoeff (p u) (gen y) k
    let costU := (m:ℝ)*R^(b+a₀+200)*R^70
    let recvHeight := (m:ℝ)*R^(b+200)
    let bound := (m:ℝ)*R^(b+a₀+271)
    let C := 2*b+a₀+200
    let principal := (m:ℝ)*(Δ i:ℝ)^(2*exponent d (2*r))
    let small := (m:ℝ)*R^((C+129:ℕ):ℝ)
    let W₁ := (m:ℝ)*R^((C+130:ℕ):ℝ)
    let lim := principal*R^(((C+130:ℕ):ℝ)-1)
    jetRowCosts q place J (fun u y k (_ : Unit) => values u y k) R c costU costU costU →
    jetRowCosts (I:=Multiplicative (Fin d → ZMod N)) q place J
      (fun u y k (_ : Unit) => values u y.toAdd k) R c costU costU costU ∧
    jetRowCosts (I:=Multiplicative (Fin d → ZMod N)) q place J
      (fun u y k j => (poly u y.toAdd k).coeff j) R 0 price price price ∧
    (∀ u (y : Multiplicative (Fin d → ZMod N)) k, (∑ t, k t) ≤ J →
      (poly u y.toAdd k).totalDegree ≤ cut+J) ∧
    0 ≤ recvHeight ∧ costU ≤ bound ∧ recvHeight+R^192 ≤ bound ∧
    2 ≤ R ∧ (0:ℝ) ≤ R^64 ∧
    costU ≤ small*Real.log 2 ∧ costU ≤ small ∧ 0 ≤ bound ∧
    20*W₁ ≤ principal*R^((C+131:ℕ):ℝ) ∧ bound ≤ (m:ℝ)*R^((b+a₀+271:ℕ):ℝ) ∧
    (m:ℝ)*R^25 ≤ bound ∧ bound ≤ lim ∧ pack ≤ lim ∧
    costU + 2*price ≤ lim := by
  intro ξ
  filter_upwards [chosenStageSingleRows e row col q place E W T h1 h2 h3 h4 h6
    hw hflow n₀ L χ z₀ r b hr hdim scale eF BF hα hc,
    rankStopActualBudget scale hα₁ b a₀,
    scale.m_top.eventually (eventually_ge_atTop 1),
    scale.D_top.eventually (eventually_ge_atTop 1),
    (smooth_top.comp scale.m_top).eventually (eventually_ge_atTop 2)] with i rows rates hm hd hR
  intro m R pack cut A N _ B₀ _ _ F _ _ _ β coord root x W₀ p U terms coeffs index J bits M z poly price
    φ₀ ii hii D G hg hdeg hdy ha hD hG hroot hcoord harch hj hm₀ hm₁ hf _ _ c gen values costU
    recvHeight bound C principal small W₁ lim data
  have hr₂ : 2 ≤ R := hR
  have hr₀ : 0 ≤ R := by linarith
  have hpack : pack ≤ principal :=
    mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le
      (show 1 ≤ (Δ i:ℝ) by exact_mod_cast hd)
      (mul_le_mul_of_nonneg_left hα₁ (by norm_num : (0:ℝ) ≤ 2))) (Nat.cast_nonneg _)
  have hprice : price ≤ principal*R^(b+14)*R^(b+11)*R^70 :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hpack (by positivity)) (by positivity)) (by positivity)
  obtain ⟨hdata,hpoly,hdeg',hrcv,_,hle,hrecv⟩ :=
    rows (B₀:=B₀) F β coord root p J bits M φ₀ ii hii D G hg hdeg hdy ha hD hG
      hroot hcoord harch hj hm₀ hm₁ hf a₀ c gen hr₂ hm data
  obtain ⟨hcost,harch',hbound,hW,hup,hlo,hlim,hprec,hpaid⟩ := rates
  exact ⟨hdata,hpoly,hdeg',hrcv,hle,hrecv,hr₂,by positivity,hcost,harch',hbound,hW,hup,hlo,hlim,
    hprec,(add_le_add le_rfl (mul_le_mul_of_nonneg_left hprice (by norm_num : (0:ℝ) ≤ 2))).trans hpaid⟩

#print axioms chosenActualRowRates
end Q484.Signed.Direct
