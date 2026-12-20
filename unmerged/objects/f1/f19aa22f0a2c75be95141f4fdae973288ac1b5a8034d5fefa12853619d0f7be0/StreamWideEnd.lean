import Q484.SingleCrystal.StreamWideLimit
namespace Q484.SingleCrystal
open Q484.Scales Filter
set_option maxHeartbeats 1900000

theorem streamWideEnd {m D : ℕ → ℕ} (h : PaperScale m D) {k : ℕ}
    (hk : 0 < k) (e : ℕ) {a : ℝ} (ha : 0 < a) (β r : ℝ) (hr : r+1 < β) :
    ∀ᶠ i in atTop,
    let U := auxU k (m i)
    ∀ {t bits degree width M T bits₀ waves rank dim : ℕ} {opBound : ℝ},
    3 ≤ t → (t:ℝ) ≤ precision a (m i) (D i)*smoothR (m i)^r →
    bits+1 ≤ U → degree ≤ (m i)^e → width ≤ 2^U →
    2*U+2*M+T+1 ≤ t → (waves:ℝ) ≤ 2^t → (rank:ℝ) ≤ 2^t →
    (dim:ℝ) ≤ 2^t → 0 ≤ opBound → opBound ≤ 2^t →
    let sz := ((t*(16*U):ℕ):ℝ)
    1 ≤ sz ∧ (degree:ℝ) ≤ 2^sz ∧ width ≤ 2^U ∧ 3*(bits:ℝ)+2*U ≤ sz ∧
    (dim:ℝ)^(bits+1) * (2^M + 2 / (2:ℝ)^bits₀)^2 *
      ((waves:ℝ) * ((1 + 2 / (2:ℝ)^bits₀) * opBound) +
       (rank:ℝ) * (1 + 2 / (2:ℝ)^bits₀) * (2^(2*U+2*M+T+1) + 2 / (2:ℝ)^bits₀))^bits + 1 ≤
      (2:ℝ)^sz ∧
    sz + 3*((U^100:ℕ):ℝ)*sz ≤ precision a (m i) (D i)/2 * smoothR (m i)^(β-1) := by
  filter_upwards [streamWideSize h hk e ha β r hr] with i size
  intro U t bits degree width M T bits₀ waves rank dim opBound ht htop hn hd hw he hwave hrank hdim hop ho sz
  obtain ⟨hsz,hfk,hbt,hcost⟩ := size ht htop hn hd
  exact ⟨hsz,hfk,hw,hbt,streamPrincipalX (bits₀:=bits₀) ht hn he hwave hrank hdim hop ho,hcost⟩
#print axioms streamWideEnd
end Q484.SingleCrystal
