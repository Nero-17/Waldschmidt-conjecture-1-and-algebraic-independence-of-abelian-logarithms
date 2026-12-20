import Q484.SignedFull.DirectOrbitRawCost
import Q484.SignedFull.DirectGridRawBudget

namespace Q484.HeightGrid.Direct
open Q484.Scales Q484.Signed.Direct Filter

theorem expandedPrec {seq Δ : ℕ → ℕ} (scale : PaperScale seq Δ)
    {k : ℕ} (hk : 2 ≤ k) (d₀ C : ℕ) (cM : ℝ)
    {α α₁ : ℝ} (ha : 0 < α) (hgap : α < α₁) :
    ∀ᶠ i in atTop,
    let m := seq i
    let t := (auxU k m)^100
    let len := k*(k*(3*2^k))
    let W := (m:ℝ)*(smoothR m)^((C+130:ℕ):ℝ)
    let height := precision ((α₁+α)/2) m (Δ i)
    let rawPrec := precision α₁ m (Δ i)
    height ≤ rawPrec ∧
    ∀ {n : ℕ} {M : ℝ}, n ≤ d₀^k*⌈(X m)^3⌉₊^k*gridS k m →
      M ≤ (m:ℝ)*(smoothR m)^cM →
      ((t:ℝ)+1)*(0+(20*W+M*((len:ℝ)+1))*((n:ℝ)+2)) ≤ 39*rawPrec ∧
      ∀ {bb : ℝ}, bb ≤ 20*W →
        gridRawPrecision height (0+(bb+M*((len:ℝ)+1))*((n:ℝ)+2)) t ≤ rawPrec := by
  filter_upwards [orbit_raw_cost scale hk d₀ (le_refl 0) (ha.trans hgap) ((C+130:ℕ):ℝ) cM,
    precision_gap scale (show (α₁+α)/2 < α₁ by linarith) k 1 0 0] with i cost gap
  intro m t len W height rawPrec
  simp only [Real.rpow_zero, one_mul, mul_one] at gap
  have gh : height ≤ rawPrec := gap
  refine ⟨gh,?_⟩
  intro n M hn hm
  have hw : 0 ≤ W := by
    have := smoothR_pos m
    unfold W
    positivity
  have hM : M ≤ precision 0 m (Δ i)*(smoothR m)^cM := by
    simpa only [precision,mul_zero,Real.rpow_zero,mul_one] using hm
  have hc := cost (len:=len) (R:=1) hn le_rfl hw le_rfl (mul_one W).le hM
  refine ⟨hc,?_⟩
  intro bb hb
  refine max_le (by unfold rawPrec precision; positivity) ?_
  have hbc : ((t:ℝ)+1)*(0+(bb+M*((len:ℝ)+1))*((n:ℝ)+2)) ≤ 39*rawPrec :=
    le_trans (mul_le_mul_of_nonneg_left (add_le_add le_rfl
      (mul_le_mul_of_nonneg_right (add_le_add hb le_rfl) (by positivity))) (by positivity)) hc
  linarith only [gh,hbc]

#print axioms expandedPrec
end Q484.HeightGrid.Direct
