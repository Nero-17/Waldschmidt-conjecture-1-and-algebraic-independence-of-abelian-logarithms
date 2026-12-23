import Q484.Quant.Reduction
import Q484.Quant.PaperPrecision
namespace Q484.Quant
open Filter Q484.Scales
open scoped Topology

theorem n15_rectangle {n r : ℕ} {E a : ℝ} (hE : criticalExponent n r < E)
    (ha : 0 < a) {d : ℕ → ℝ} (hd : Tendsto d atTop atTop) :
    ∃ θ : ℝ, 0 < θ ∧ θ < 1 ∧
      ((1 + θ) * ((n*r : ℕ) : ℝ)) ^ (stoppingDimension n r - 1) *
        ((stoppingDimension n r - 1).factorial : ℝ) < E ∧
      (∀ w η : ℝ, 0 < w → 0 < η →
        ((1 + θ) * a * ((n*r : ℕ) : ℝ) + η / (2*w)) * w <
          (1 + θ) * a * ((n*r : ℕ) : ℝ) * w + η) ∧
      (∀ᶠ i in atTop, ∀ m : ℕ,
        40 * precision ((1 + θ / 2) * a / 2) m ⌈d i⌉₊ ≤
          30 * ((m : ℝ) * d i ^ ((1+θ)*a))) := by
  let cost := fun θ : ℝ => ((1 + θ) * ((n*r : ℕ) : ℝ)) ^ (stoppingDimension n r - 1) *
    ((stoppingDimension n r - 1).factorial : ℝ)
  have h0 : cost 0 < E := by simpa only [cost,add_zero,one_mul,criticalExponent] using hE
  have hc : Continuous cost := by unfold cost; fun_prop
  have he : ∀ᶠ θ in 𝓝[>] (0:ℝ), cost θ < E :=
    (hc.continuousAt.eventually (gt_mem_nhds h0)).filter_mono nhdsWithin_le_nhds
  have h1 : ∀ᶠ θ in 𝓝[>] (0:ℝ), θ < 1 :=
    (gt_mem_nhds zero_lt_one : ∀ᶠ θ in 𝓝 (0:ℝ), θ < 1).filter_mono nhdsWithin_le_nhds
  obtain ⟨θ,hθ,hlt,hcost⟩ := (eventually_mem_nhdsWithin.and (h1.and he)).exists
  have hpos : 0 < θ := hθ
  refine ⟨θ,hpos,hlt,hcost,?_,(paper_precision_slack hd ha hpos).2⟩
  intro w η hw hη
  rw [add_mul]
  have ht : η / (2*w) * w = η / 2 := by field_simp
  rw [ht]
  linarith
end Q484.Quant
