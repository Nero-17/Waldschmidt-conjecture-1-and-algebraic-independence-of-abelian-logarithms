import Q484.SignedFull.PricePairedIndex
import Q484.SignedFull.PhysicalPathBudget

namespace Q484.HeightGrid
open Q484.Signed Q484.Scales Q484.Criterion Q484.Tensor Q484.Smooth Q484.Spectral
open Filter NumberField IsDedekindDomain
open scoped Classical NumberField
set_option maxHeartbeats 3000000
set_option maxRecDepth 8192

theorem physicalPairedBudget {seq D : ℕ → ℕ} (hPaper : PaperScale seq D)
    {k : ℕ} (hk : 0 < k) (e f : ℕ) (B : ℝ) (P : Type) [Fintype P] [DecidableEq P] :
    ∀ᶠ i in atTop,
    let m := seq i
    let u := auxU k m
    let t := u^100
    ∀ (F Base L : Type) [Field F] [NumberField F] [Field Base] [NumberField Base]
      [Algebra Base F] [Field L] [NumberField L] [Algebra L F] [Algebra L ℂ]
      (p : ℕ) [Fact p.Prime] (place : Ideal (𝓞 Base)) [place.IsMaximal]
      [place.LiesOver (Ideal.span {(p : ℤ)})] (d : ℕ) {h m₀ N₂ s₀ ρ : ℕ},
      (Module.finrank ℚ F : ℝ) + Q484.Division.rootDiscr F ≤ B*(m:ℝ)^e → d ≤ m^f →
      0 < Fintype.card (sliceData h m₀ N₂ s₀) →
      ((m₀*s₀ : ℕ):ℝ) + Real.logb 2 (Fintype.card (sliceData h m₀ N₂ s₀)) ≤ (u:ℝ)/2 →
      let digits := m^14
      let entryCap := (2:ℝ)^((m:ℝ)^13)
      ∀ copies rep : ℕ, 0 < copies → 0 < rep → 0 < h →
      Real.logb 2 ((copies:ℝ)*rep*h) ≤ ((m₀*s₀:ℕ):ℝ) + Real.logb 2 (Fintype.card (sliceData h m₀ N₂ s₀)) + 1/(u:ℝ)^201 →
      (ρ:ℝ)/((copies:ℝ)*rep*h) ≤ ((u:ℝ)^500)⁻¹ →
    let s := m₀*s₀
    let X := sliceWords m₀ s₀ × sliceEndpoint h m₀ N₂ s₀
    let Y := sliceEndpoint h m₀ N₂ s₀
    let K := ↥(primesOverFinset place (𝓞 F)) × (P → Fin (t*d+1)) × (F →ₐ[L] ℂ)
    let State := Fin copies × (Fin rep × Fin h)
    let deg := 1 + t*(2 + 2*s)
    let mass := (Fintype.card K : ℝ) * (Fintype.card (StationPath s State (State ⊕ Fin ρ)) : ℝ)^t
    m ≤ digits * deg ∧
    Fintype.card (PairedIndex digits deg K) ≤ 2^u ∧
    Real.sqrt (Fintype.card ((Fin t → X) × (Fin t → Y))) *
      (2 * (mass * ((deg : ℝ) * (2 / (2 : ℝ)^digits) * entryCap^deg))) +
      Real.sqrt (Fintype.card ((Fin t → X) × (Fin t → Y))) *
      (2 * (mass * (2 * (2 * (digits : ℝ) + 1))^deg) / (2 : ℝ)^m) ≤ (2:ℝ)^(-((u:ℝ)^400)) := by
  filter_upwards [pricePairedIndex hPaper hk e f B P,physicalPathBudget hPaper hk] with i hpair hpath
  intro m u t F Base L _ _ _ _ _ _ _ _ _ p hp place _ hplace d h m₀ N₂ s₀ ρ hf hd hw hsize
  have hw' : (1:ℝ) ≤ Fintype.card (sliceData h m₀ N₂ s₀) := by exact_mod_cast hw
  have hs : m₀*s₀ ≤ u := by
    apply Nat.cast_le (α:=ℝ) |>.mp
    linarith [Real.logb_nonneg (by norm_num : (1:ℝ) < 2) hw', Nat.cast_nonneg (α:=ℝ) u]
  obtain ⟨hc,hp'⟩ := hpair F Base L p place d (m₀*s₀) hf hd hs
  have hcap : (2:ℝ)^((m:ℝ)^13) = (2:ℝ)^(m^13) := by rw [← Nat.cast_pow,Real.rpow_natCast]
  rw [hcap]
  exact hpath (ρ:=ρ) hw hsize hc hp'

end Q484.HeightGrid
