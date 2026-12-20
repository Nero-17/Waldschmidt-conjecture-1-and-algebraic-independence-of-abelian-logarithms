import Q484.SignedFull.DirectPsiManyRowActual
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
theorem psiManyTorsionRows_dyadic [Nonempty (MarkParam I₀ (PairIndex I₀))] (e : Fin d ≃ Col I₀ (PairIndex I₀)) (row col : PairIndex I₀ → I₀)
    (q : ℕ) [Fact q.Prime] (place : Ideal (𝓞 Base)) [place.IsMaximal]
    [place.LiesOver (Ideal.span {(q : ℤ)})] (n : K) (g₂ : PsiAxis I₀ → K)  (E : I₀ → WeierstrassCurve ℚ) (W T : I₀ → PowerSeries ℚ)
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
    ∀ [NeZero N] {B₀ : PsiAxis I₀ → Type} {S : Type} [∀ i, AddCommGroup (B₀ i)] [Fintype S] (F : Type) [Field F] [NumberField F] [Algebra K F] [Algebra Base F]
      (β : ∀ i, killedBy N (B₀ i) ≃+ ZMod N × ZMod N) (coord : ∀ i, B₀ i → Fin 3 → F) (root : ZMod N → F),
    let x := fun y : Fin d → ZMod N => chosenManyGeneratorPoint e β coord root (Multiplicative.ofAdd y)
    let W := chosenManyGeneratorField (I:=I₀) (J:=PairIndex I₀) (algebraMap K F n) (fun t => algebraMap K F (g₂ t))
    ∀ (p : S → MvPolynomial (Unit × P L) F),
    let U := fun u => psiManyChartSeries (fun i => algebraMap ℚ F ((E i).c₄/12)) n₀ row col
      (fun i => PowerSeries.map (algebraMap ℚ F) (ξ i)) χ (p u)
    let terms := fun u => chosenTotalTerms (U u)
    let P := fun u => chosenTotalCoeff (U u)
    let index := fun (_ : S) => @chosenTotalIndex (MarkParam I₀ (PairIndex I₀)) _
    ∀ (J bits c : ℕ) (M : ℝ),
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
    (∀ i P, N • P = 0 → ∀ j, IsIntegral ℤ (((12*N^4:ℕ):F)*coord i P j)) →
    (∀ (σ : F →+* ℂ) i P, N • P = 0 → ∀ j, ‖σ (coord i P j)‖ ≤ Real.exp M) →
    (J:ℝ) ≤ A → 0 ≤ M → M ≤ R^(b+2) →
    c ≤ ⌈R^31⌉₊^2 → (Module.finrank ℚ F : ℝ) + Q484.Division.rootDiscr F ≤ BF*(m:ℝ)^eF →
    jetRowCosts q place J a R c price price price ∧
      ∀ u y k, (∑ i,k i) ≤ J → (poly u y k).totalDegree ≤ cut + J := by
  intro ξ
  filter_upwards [psiManyTorsionRows_actual e row col q place n g₂ (fun i => (E i).c₄/12) n₀ ξ L χ z₀ r b hr hdim scale eF BF (C₁:=C₁) hα,
    psiManyDyadicStage E W T h1 h2 h3 h4 h6 hw hflow n₀ scale hα hc b L] with i rows dy
  intro m R pack cut A N _ B₀ S _ _ F _ _ _ _ β coord root x W₀ p U terms P index J bits c M z poly a
    price φ₀ ii hii D G hg hdeg hdy ha hD hG
  obtain ⟨hcut,hQ,hprice,hdata⟩ := dy φ₀ ii hii p D bits G hg hdeg hdy ha hD hG
  exact rows (B₀:=B₀) (S:=S) F β coord root p J bits c M hcut hQ hprice (hdata row col χ)
#print axioms psiManyTorsionRows_dyadic
end Q484.Signed.Direct
