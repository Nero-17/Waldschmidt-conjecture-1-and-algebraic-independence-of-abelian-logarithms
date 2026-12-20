import Q484.SignedFull.DirectPsiManyCoordLong
import Q484.SignedFull.DirectPsiManyRowDyadic
import Q484.HeightFull.ChosenManyPsiDyadicStage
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


open Q484.Scales Filter Q484.HeightDisk
open Q484.CrystalFull Q484.HeightFull
theorem psiManyTorsionRows_coord [Nonempty (MarkParam I₀ (PairIndex I₀))] (e : Fin d ≃ Col I₀ (PairIndex I₀)) (row col : PairIndex I₀ → I₀)
    (q : ℕ) [Fact q.Prime] (place : Ideal (𝓞 Base)) [place.IsMaximal]
    [place.LiesOver (Ideal.span {(q : ℤ)})] (n : K) (B : PsiAxis I₀ → WeierstrassCurve K)
    (input : ∀ i (σ : K →+* ℂ), ∃ L, SignedPointPeriod ((B i).map σ) L)
    (a1 : ∀ i, IsIntegral ℤ (B i).a₁) (a2 : ∀ i, IsIntegral ℤ (B i).a₂)
    (a3 : ∀ i, IsIntegral ℤ (B i).a₃) (a4 : ∀ i, IsIntegral ℤ (B i).a₄)
    (a6 : ∀ i, IsIntegral ℤ (B i).a₆)  (E : I₀ → WeierstrassCurve ℚ) (W T : I₀ → PowerSeries ℚ)
    (h1 : ∀ i, IsIntegral ℤ (E i).a₁) (h2 : ∀ i, IsIntegral ℤ (E i).a₂) (h3 : ∀ i, IsIntegral ℤ (E i).a₃)
    (h4 : ∀ i, IsIntegral ℤ (E i).a₄) (h6 : ∀ i, IsIntegral ℤ (E i).a₆)
    (hw : ∀ i, LongWEquation (E i) (W i)) (hflow : ∀ i, PowerSeries.derivative (PowerSeries.X*T i) = PowerSeries.subst (PowerSeries.X*T i) (longField (E i) (W i)))
 (n₀ : ℕ) (L : PsiAxis I₀ → Type) [∀ i, Fintype (L i)] (χ : Sigma L ≃ PairIndex I₀) (z₀ : I₀ → ℚ)
    (r b : ℕ) (hr : 1 ≤ r) (hdim : 1 ≤ d)
    {seq Δ : ℕ → ℕ} (scale : PaperScale seq Δ) (eF : ℕ) (BF : ℝ) {α C₁ : ℝ} (hα : 0 ≤ α) (hc : 1 ≤ C₁) :
    let ξ := fun i => scalarSeries (longX (W i)⁻¹ (T i) (E i).b₂)

    ∀ᶠ i in atTop, let m := seq i
    let R := smoothR m
    let pack := precision α m (Δ i)
    let cut := ⌈C₁*pack⌉₊
    let A := pack*R^(b+14)
    let N := m^(2*r)
    ∀ [NeZero N] (F : Type) [Field F] [NumberField F] [Algebra K F] [Algebra Base F] [DecidableEq F]
      (k : Type) [Field k] [DecidableEq k] (D₀ : PsiAxis I₀ → WeierstrassCurve k)
      (_ : ∀ i, Nat.card {P : (D₀ i).toAffine.Point // N • P = 0} = N^2),
      let E' := fun i => (B i).baseChange F
      ∀ equiv : ∀ i, killedBy N (E' i).toAffine.Point ≃+ killedBy N (D₀ i).toAffine.Point,
      ∃ slopes : ∀ i, (D₀ i).toAffine.Point → F,
      let coord := fun i => psiManyCoord (D₀ i) (E' i) (equiv i) (slopes i)
      (∀ i, JetModelSlopeLaw (D₀ i) (E' i) (equiv i) (slopes i)) ∧
      ∀ {S : Type} [Fintype S] (β : ∀ i, killedBy N (D₀ i).toAffine.Point ≃+ ZMod N × ZMod N)
        (root : ZMod N → F),
    let x := fun y : Fin d → ZMod N => chosenManyGeneratorPoint e β coord root (Multiplicative.ofAdd y)
    let W := chosenManyGeneratorField (I:=I₀) (J:=PairIndex I₀) (algebraMap K F n) (fun t => algebraMap K F ((B t).c₄/12))
    ∀ (p : S → MvPolynomial (Unit × P L) F),
    let U := fun u => psiManyChartSeries (fun i => algebraMap ℚ F ((E i).c₄/12)) n₀ row col
      (fun i => PowerSeries.map (algebraMap ℚ F) (ξ i)) χ (p u)
    let terms := fun u => chosenTotalTerms (U u)
    let P := fun u => chosenTotalCoeff (U u)
    let index := fun (_ : S) => @chosenTotalIndex (MarkParam I₀ (PairIndex I₀)) _
    ∀ (J bits c : ℕ),
    let z := fun i => algebraMap ℚ F (z₀ i)
    let poly := fun u y k => jetCut
      ((chosenPsiSeries e row col W (x y) (terms u) (P u) (index u) k).layer z) cut
    let a := fun u y k j => (poly u y k).coeff j
    let price := A*R^(b+11)*R^70
    ∀ (φ₀ : F →+* ℂ) (ii : F), φ₀ ii = Complex.I →
    ∀ (D : ℕ) (G : ℝ), 0 ≤ G → (∀ a, (p a).totalDegree ≤ D) →
    (∀ a j, ∃ x y : ℤ, (2:F)^bits * (p a).coeff j = (x:F)+(y:F)*ii) →
    (∀ (ψ : F →+* ℂ) a j, ‖ψ ((p a).coeff j)‖ ≤ Real.exp G) →
    (D:ℝ) ≤ (m:ℝ)*R^(b+7) → G+bits*Real.log 2 ≤ (m:ℝ)*R^(b+7) →
    (∀ t, root t ^ N = 1) →
    (J:ℝ) ≤ A →
    c ≤ ⌈R^31⌉₊^2 → (Module.finrank ℚ F : ℝ) + Q484.Division.rootDiscr F ≤ BF*(m:ℝ)^eF →
    jetRowCosts q place J a R c price price price ∧
      ∀ u y k, (∑ i,k i) ≤ J → (poly u y k).totalDegree ≤ cut + J := by
  intro ξ
  filter_upwards [psiManyTorsionRows_dyadic e row col q place n (fun i => (B i).c₄/12)
    E W T h1 h2 h3 h4 h6 hw hflow n₀ L χ z₀ r b hr hdim scale eF BF hα hc,
    scale.m_top.eventually (psiManyCoord_long_bounds B input a1 a2 a3 a4 a6 r b)] with i rows bound
  intro m R pack cut A N _ F _ _ _ _ _ k _ _ D₀ card E' equiv
  obtain ⟨slopes,law,hcoord,harch,hM,hM'⟩ := bound F k D₀ card equiv
  refine ⟨slopes,?_⟩
  intro coord
  refine ⟨law,?_⟩
  intro S _ β root x W₀ p U terms P index J bits c z poly a price φ₀ ii hii D G hg hdeg hdy ha hD hG hroot hj hcard hf
  exact rows (B₀:=fun i => (D₀ i).toAffine.Point) (S:=S) F β coord root p J bits c (R^2)
    φ₀ ii hii D G hg hdeg hdy ha hD hG hroot hcoord harch hj hM hM' hcard hf
#print axioms psiManyTorsionRows_coord
end Q484.Signed.Direct
