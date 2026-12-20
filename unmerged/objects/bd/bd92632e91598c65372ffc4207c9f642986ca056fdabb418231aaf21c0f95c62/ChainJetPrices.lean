import Q484.SingleCrystal.ChainJetRound
import Q484.SingleCrystal.ChainJetWord
import Q484.SingleCrystal.ChainJetScale
import Q484.Scales.PaperDefs
namespace Q484.JointCrystal
open Q484.PositiveSection Q484.Scales Filter
set_option maxHeartbeats 2000000
set_option maxRecDepth 8192
theorem chainJetPrices (I : Type) [Fintype I] (l k b t C e exponent : ℕ)
    (a f G : ℝ) (ha : 0 ≤ a) (hf : 0 ≤ f) (hg : 0 ≤ G)
    (hk : k+65 ≤ t) (hb : b+7 ≤ t+1) (he : t+133 ≤ exponent) :
    ∀ᶠ m : ℕ in atTop, ∀ D : ℕ,
    let R := smoothR m
    let P := precision 0 m D
    let M := ⌈P * R^((t+1:ℕ):ℝ)⌉₊
    let d := C * (M+1)
    let J := m * ⌈R⌉₊^(k+65)
    let H := Real.log (max 1 (Real.exp (a*M) * Real.exp (f*P) + 2)) + (m:ℝ)*R^(b+7)
    let W := zeroWordHeight I l J d e H G
    let E := d + J*e
    let L := Real.log (((E:ℝ)+1)^Fintype.card I)
    ∀ A B H₀ T : ℝ, A ≤ R^132 → B ≤ R^132 → 0 ≤ H₀ → H₀ ≤ R^132 →
      T ≤ m*R^(exponent+6) →
    ∃ bits : ℕ, 0 ≤ W + H₀*E + L ∧
      T + (⌈R^31⌉₊^2:ℕ)*(W + H₀*E + L) ≤ bits * Real.log 2 ∧
      (max 0 W + A*E + L)/Real.log 2 ≤ m*R^(exponent+72) ∧
      (bits:ℝ) ≤ m*R^(exponent+72) ∧
      (W + (B+A)*E + L)/Real.log 2 ≤ m*R^(exponent+72) := by
  have ev (x : ℝ) := smooth_top.eventually (eventually_ge_atTop x)
  filter_upwards [ev 16,ev G,ev (Fintype.card I),ev (Real.log ((l:ℝ)+1)),
    ev (Real.log (((Fintype.card I:ℝ)+1)*((e:ℝ)+1)^Fintype.card I)),eventually_ge_atTop 1,
    chainJetScale k b t C e a f ha hf hk hb] with m hr hg' hc hl hK hm hs
  intro D
  simp only [precision,mul_zero,zero_mul,Real.rpow_zero,mul_one,Real.rpow_natCast]
  intro A B H₀ T hA hB h₀ h₁ ht
  obtain ⟨hu,hj,hd,hH,hH',hu'⟩ := hs
  obtain ⟨hw,hw',hl₀,hl'⟩ := chainJetWord I l _ _ e _ G _ (smoothR m) hr hu hj hd hH hH' hg hg' hc hl hK hu'
  exact chainJetRound hm (le_trans (by norm_num : (4:ℝ) ≤ 16) hr)
    (by omega : t+5+134 ≤ exponent+6) hd hw hw' hl₀ hl' hA hB h₀ h₁ ht
#print axioms chainJetPrices
end Q484.JointCrystal
