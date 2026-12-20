import Q484.SignedFull.SinglePsiScale23
import Q484.SignedFull.Rank61SinglePsiSample22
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
theorem rank61SinglePsiPaid22 {d₁ : ℕ} (single : Fin d₁ ≃ SingleCol I₀ (PairIndex I₀)) [Nonempty (MarkParam I₀ (PairIndex I₀))] (e : Fin d ≃ Col I₀ (PairIndex I₀)) (row col : PairIndex I₀ → I₀)
    (q : ℕ) [Fact q.Prime] (place : Ideal (𝓞 Base)) [place.IsMaximal]
    [place.LiesOver (Ideal.span {(q : ℤ)})] (n : ℚ)  (E : WeierstrassCurve ℚ) (W T : PowerSeries ℚ)
    (h1 : IsIntegral ℤ E.a₁) (h2 : IsIntegral ℤ E.a₂) (h3 : IsIntegral ℤ E.a₃)
    (h4 : IsIntegral ℤ E.a₄) (h6 : IsIntegral ℤ E.a₆)
    (hw : LongWEquation E W) (hflow : PowerSeries.derivative (PowerSeries.X*T) = PowerSeries.subst (PowerSeries.X*T) (longField E W))
 (n₀ : ℕ) (L : PsiAxis I₀ → Type) [∀ i, Fintype (L i)] (χ : Sigma L ≃ PairIndex I₀) (z₀ : I₀ → Base)
    (r b : ℕ) (hr : 1 ≤ r) (hdim : 1 ≤ d) (hd₁ : 1 ≤ d₁)
    {seq Δ : ℕ → ℕ} (scale : PaperScale seq Δ) (eF : ℕ) (BF : ℝ) {α C₁ : ℝ} (hα : 0 ≤ α) (hc : 1 ≤ C₁) :
    let ξ := scalarSeries (longX W⁻¹ T E.b₂)

    ∀ᶠ i in atTop, let m := seq i
    let R := smoothR m
    let pack := precision α m (Δ i)
    let cut := ⌈C₁*pack⌉₊
    let A := pack*R^(b+14)
    let N := m^(2*r)
    ∀ [NeZero N] {B₀ S : Type} [AddCommGroup B₀] [Fintype S] (F : Type) [Field F] [NumberField F] [Algebra Base F]
      (β : killedBy N B₀ ≃+ ZMod N × ZMod N) (coord : B₀ → Fin 3 → F) (root : ZMod N → F),
    let x := fun y : Fin d → ZMod N => chosenGeneratorPoint e β coord root (Multiplicative.ofAdd y)
    let W := chosenGeneratorField (I:=I₀) (J:=PairIndex I₀) (algebraMap ℚ F n) (algebraMap ℚ F (E.c₄/12))
    ∀ (p : S → MvPolynomial (Unit × P L) F),
    let U := fun u => psiChartSeries (algebraMap ℚ F (E.c₄/12)) n₀ row col
      (PowerSeries.map (algebraMap ℚ F) ξ) χ (p u)
    let terms := fun u => chosenTotalTerms (U u)
    let P := fun u => chosenTotalCoeff (U u)
    let index := fun (_ : S) => @chosenTotalIndex (MarkParam I₀ (PairIndex I₀)) _
    ∀ (J bits : ℕ) (M : ℝ),
    let z := fun i => algebraMap Base F (z₀ i)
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
    ∀ [Nonempty ↥(primesOverFinset place (𝓞 F))],
    jetRowCosts q place J (fun u (y : Fin d₁ → ZMod N) k m =>
      (rank61SingleSymbolic e single row col W (x (y ∘ single.symm ∘ collapseCol ∘ e))
        (chosenPsiCut (terms u) (P u) (index u) z cut) k).coeff m) R 0 (price*R^70) (price*R^70) (price*R^70) := by
  intro ξ
  filter_upwards [rank61SinglePsiSample22 single e row col q place n E W T h1 h2 h3 h4 h6 hw hflow n₀ L χ z₀ r b hr hdim
    scale eF BF (C₁:=C₁) hα hc, scale.m_top.eventually psiRowScale, psiRowFieldSize scale eF BF hα,
    scale.D_top.eventually (eventually_ge_atTop 1),
    (smooth_top.comp scale.m_top).eventually (eventually_ge_atTop (d:ℝ))] with i rows hs field hΔ hd
  intro m R pack cut A N _ B₀ S _ _ F _ _ _ β coord root x W₀ p U terms P index J bits M z
    price φ₀ ii hii D G hg₀ hdeg hdy ha hD hG hroot hint hcoord hJ hm hM hfield _
  obtain ⟨hmR,hN,hR⟩ := hs r hr
  have hR1 : 1 ≤ R := le_trans (by norm_num : (1:ℝ) ≤ 2) hR
  have hp : (m:ℝ) ≤ pack := le_mul_of_one_le_right (Nat.cast_nonneg _)
    (Real.one_le_rpow (Nat.one_le_cast.mpr hΔ) (show 0 ≤ 2*α by positivity))
  have hw : pack ≤ A := le_mul_of_one_le_right ((Nat.cast_nonneg m).trans hp) (one_le_pow₀ hR1)
  have hA : 1 ≤ A := (one_le_pow₀ hR1).trans (hmR.trans (hp.trans hw))
  obtain ⟨bound,hg,hf,hp₀,hh,hcost,hB,hrecv,harch⟩ :=
    singlePsiScale23 R A (ballThreshold F) b J d hR hA hJ hd ((field F hfield).1.trans hw)
  exact rows (B₀:=B₀) (S:=S) F β coord root p J bits M φ₀ ii hii D G hg₀ hdeg hdy ha hD hG
    hroot hint hcoord hJ hm hM hfield (price*R^70) bound hd₁ hN hR hg hf hp₀ hh hcost hB hrecv harch
#print axioms rank61SinglePsiPaid22
end Q484.Signed.Direct
