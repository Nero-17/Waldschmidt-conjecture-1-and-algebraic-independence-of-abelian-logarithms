import U29StationGeneralApplication
import U29UniformRhoDecay
import U29StationSavingBudget
import Q484.Spectral.StationDiameter
import Q484.Upper.PhysicalCard

namespace Q484.Unnumbered20
open Q484.Spectral Q484.Tensor Q484.Perimeter Q484.Criterion Q484.OneEquation Real
open Q484.Scales Q484.Upper Filter
open scoped Classical
set_option maxHeartbeats 6000000
set_option synthInstance.maxSize 8192
set_option maxRecDepth 8192

private theorem physicalLogCap (n e : ℕ) (h : n ≤ 2^e) :
    log n / log 2 ≤ (e:ℝ) := by
  rw [Real.log_div_log]
  by_cases hn : n = 0
  · rw [hn,Nat.cast_zero,Real.logb_zero]
    exact Nat.cast_nonneg _
  have hp : (0:ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero hn
  have hc : (n:ℝ) ≤ (2:ℝ)^e := by exact_mod_cast h
  have hb : (1:ℝ) < 2 := by norm_num
  have hx := Real.logb_le_logb_of_le hb hp hc
  rwa [Real.logb_pow,Real.logb_self_eq_one hb,mul_one] at hx

private theorem physicalDiameterCap {s d stage : ℕ} (hs : 0 < s)
    (hsize : s ≤ stage) (hd : d ≤ 2^stage) (hu : 40 ≤ (stage:ℝ)) :
    siteDiameter (chainPosition s (stage:ℝ)) *
      (log (Fintype.card (ChainEntries s d (stage^100))) / log 2) ≤
        10*(stage:ℝ)^101 := by
  unfold siteDiameter
  rw [stationDiameter hs hu (by exact_mod_cast hsize),one_mul]
  apply (physicalLogCap _ _ (physicalChainCard (stage^100) hsize hd)).trans
  push_cast
  calc
    _ = 5*(stage:ℝ)^101 := by rw [show (101:ℕ) = 1+100 by decide,pow_add,pow_one,mul_assoc]
    _ ≤ _ := mul_le_mul_of_nonneg_right (by norm_num) (by positivity)

theorem u29_station_contradiction {m D : ℕ → ℕ} (paper : PaperScale m D)
    {k : ℕ} (hk : 0 < k) {a : ℝ} (ha : 0 < a)
    (extension : atg33Placement25) (comparison : atg34Comparison25)
    (boundary : ATG58Boundary71Plane25) :
    ∀ᶠ i in atTop,
    let stage := auxU k (m i)
    let U := (stage:ℝ)
    let t := stage^100
    let q := upperQ a (m i) (D i)
    ∀ (s d cardF cardL : ℕ), 0 < s → s ≤ stage → 0 < d → d ≤ 2^stage →
      40 ≤ U → cardF+cardL+cardF ≤ stage →
      ∀ Zfinal G : StationStreams s d t → ℝ,
      (∀ x, ∃ n : ℤ, Zfinal x = (n:ℝ)/2^(m i)) →
      (∀ x, ∃ n : ℤ, G x = 2^q*(n:ℝ)) →
      let ref := identityPower s d t ∘ streamEntries s d t
      let γ := (sqrt (1+4*((U^20)⁻¹)^2)-1)/2
      let w := ∑ b : SharedEdge s t, (log (Fintype.card (edgeAlphabet d b)) / log 2) *
        Q484.Tensor.δ (chainPosition s U '' edgeSupport b)
      let M := w - (t:ℝ)*γ/2 + 3*((103:ℝ)+cardF+cardL+cardF)*U
      frob (ref - Zfinal - G) ≤ (2:ℝ)^(-(U^350)) → 0 ≤ M →
      geodesicLogBound (chainPosition s U) (siteBasis s d t)
        (grouped s d t (Zfinal ∘ (streamEntries s d t).symm)) M → False := by
  filter_upwards [u29UniformRhoDecay paper hk ha] with i decay
  intro stage U t q s d cardF cardL hs hsize hd hdU hu hc Zfinal G hZ hG ref γ w M herr hM hz
  have hsu : (s:ℝ) ≤ U := by unfold U; exact_mod_cast hsize
  have hc' : (cardF:ℝ)+cardL+cardF ≤ U := by unfold U; exact_mod_cast hc
  let ε := frob (ref - Zfinal - G) / frob (identityPower s d t)
  let ρ := u29UpperRho (m i) q ε
  have hy := identityPower_frob s d t hd
  have hn : 0 ≤ frob (ref - Zfinal - G) := sqrt_nonneg _
  have he : 0 ≤ ε := div_nonneg hn (zero_le_one.trans hy)
  have he' : ε ≤ (2:ℝ)^(-(U^350)) := (div_le_self hn hy).trans herr
  obtain ⟨hr,hr',_,hrU⟩ := decay.2 ε he he'
  have small : ρ * U^101 ≤ 1 :=
    hrU.trans (inv_le_one_of_one_le₀ (show 1 ≤ U by linarith only [hu]))
  have budget := (u29_station_saving_budget U ρ cardF cardL hu hc' hr hr' small).2.2.2.2
  have cap := physicalDiameterCap hs hsize hdU hu
  have station := u29_station_general_application extension comparison boundary
    (j := m i) (q := q) (U := U) (M := M) Zfinal G hZ hG decay.1 hd hs hu hsu hM hz hr'
  have top : w ≤ M + ρ * (10*U^101) + (1+2*γ)*patternEntropy ρ :=
    station.trans (add_le_add (add_le_add le_rfl (mul_le_mul_of_nonneg_left cap hr)) le_rfl)
  have ht : (t:ℝ) = U^100 := by unfold t U; rw [Nat.cast_pow]
  unfold M at top
  rw [ht] at top
  change 3*((103:ℝ)+cardF+cardL+cardF)*U + ρ*(10*U^101) +
    (1+2*γ)*patternEntropy ρ < U^100*γ/2 at budget
  linarith only [top,budget]

#print axioms u29_station_contradiction
end Q484.Unnumbered20
