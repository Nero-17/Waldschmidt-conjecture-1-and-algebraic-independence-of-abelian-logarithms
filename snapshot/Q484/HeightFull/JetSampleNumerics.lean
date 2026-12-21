import Q484.HeightFull.JetBudgetGrowth
import Q484.QuantFull.TowerFinalGrowth
import Q484.MixedFull.SampleNumerics
import Q484.OneEquation.LayerBall

namespace Q484.HeightFull
open Q484.PositiveSection Q484.Scales Filter Q484.QuantTheta Q484.Mixed
open Q484.Division Q484.Local NumberField
set_option maxHeartbeats 3600000

theorem jetSampleNumerics (I : Type) [Fintype I] (l b w p c ef : ℕ) {G : ℝ} (hG : 0 ≤ G) :
    ∀ᶠ m : ℕ in atTop,
    let R := smoothR m
    let J := jetOrder m
    let n := ⌈R^31⌉₊^2
    ∀ (F : Type) [Field F] [NumberField F],
    (Module.finrank ℚ F:ℝ) + Q484.Division.rootDiscr F ≤ (m:ℝ)^ef →
    ∀ (u : ℝ), ((w+w+50+130:ℕ):ℝ) ≤ u →
    ∀ (d : ℕ) (H B₀ B₁ B A : ℝ), (d:ℝ) ≤ (m:ℝ) * R^w → 0 ≤ H → H ≤ (m:ℝ) * R^w →
    0 ≤ B₀ → B₀ ≤ R^w → 0 ≤ B₁ → B₁ ≤ R^w → 0 ≤ B → B ≤ R^w → 0 ≤ A → A ≤ R^w →
    let D := d+J*b
    let M := zeroWordHeight I l J d b H G
    let C := Real.log (((D:ℝ)+1)^Fintype.card I)
    let recv := (H + d*B₁ + J*(G + b*B₁ + Real.log p)) / Real.log 2
    let row := M+B₀*D+C
    let budget := (M+(B+A)*D+C)/Real.log 2
    let arch := (max 0 M + A*D+C)/Real.log 2
    let size := (m:ℝ)*R^u
    let bits := ⌈(ballThreshold F + n*row) / Real.log 2⌉₊
    let extra := (2*((c+2:ℕ):ℝ)+2)*((n:ℝ)+((c+2:ℕ):ℝ)+1)
    0 ≤ row ∧
    ballThreshold F + n*row ≤ (bits:ℝ)*Real.log 2 ∧
    0 ≤ extra ∧
    1 + ((c+2:ℕ):ℝ) * (((n:ℝ)+1)^(c+2) * (((n:ℝ)+1)^(c+2)+1)) ≤ (2:ℝ)^extra ∧
    ((bits:ℝ) + (budget+recv) + Real.log ((n.factorial:ℝ)^(c+2)) / Real.log 2 + extra) *
      Real.log 2 ≤ size*Real.log 2 ∧
    max ((2:ℝ)^bits) ((2:ℝ)^recv * (n.factorial:ℝ)^(c+2)) ≤ (2:ℝ)^size ∧
    (2:ℝ)^arch + ((c+2:ℕ):ℝ) * (((n:ℝ)+1)^(c+2) *
      ((2:ℝ)^arch * ((n:ℝ)+1)^(c+2)+1)) ≤ (2:ℝ)^size := by
  obtain ⟨aux,scale⟩ := PaperScale.identity_scale
  filter_upwards [jetBudgetGrowth I l b w p hG, layerBallThreshold ef,
    towerFinalGrowth scale ((w+w+50:ℕ):ℝ) (c+2),
    smooth_top.eventually (eventually_ge_atTop 1)] with m hw hb hf hr
  intro R J n F _ _ hF u hu d H B₀ B₁ B A hd hh hh' hb₀ hb₀' hb₁ hb₁' hB hB' ha ha'
    D M C recv row budget arch size bits extra
  obtain ⟨hr₀,hrow,hbudget,hrecv,ha₀,harch⟩ :=
    hw d H B₀ B₁ B A hd hh hh' hb₀ hb₀' hb₁ hb₁' hB hB' ha ha'
  have hx := (hb F hF).trans (le_mul_of_one_le_right (Nat.cast_nonneg (α:=ℝ) m)
    (one_le_pow₀ (show 1 ≤ R from hr) (n:=w+w+50)))
  have step := hf (ballThreshold F) row budget recv arch
  rw [Real.rpow_natCast] at step
  obtain ⟨hc,hv,hu'⟩ := step hx hrow hbudget hrecv harch u (by simpa only [Nat.ceil_natCast] using hu)
  exact ⟨hr₀,sampleNumerics n (c+2) (ballThreshold F+n*row) (budget+recv) recv arch
    (size*Real.log 2) size size ha₀ hc hv hu'⟩

#print axioms jetSampleNumerics
end Q484.HeightFull
