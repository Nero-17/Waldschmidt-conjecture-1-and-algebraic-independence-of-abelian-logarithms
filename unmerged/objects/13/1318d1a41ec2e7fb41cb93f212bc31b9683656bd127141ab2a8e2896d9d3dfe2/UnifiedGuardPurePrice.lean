import Q484.JointCrystal.Entry75JinPureCosts
import Q484.MixedFull.MixedFamilyEval
namespace Q484.HeightGrid
open Q484.Local Q484.Mixed NumberField
open scoped Classical
set_option maxHeartbeats 1000000
variable {F S Atom Term : Type} [Field F] [NumberField F] {d J r : ℕ}
    (support : S → (Fin d → ℕ) → Finset Term)
    (coeff : S → (Fin d → ℕ) → Term → F)
    (words : S → (Fin d → ℕ) → Term → List Atom) (x : Atom → F)

theorem guardPurePrice {H B C : ℝ} (hC : 1 ≤ C)
    (hl : ∀ u k, (∑ j, k j) ≤ J → ∀ t ∈ support u k, (words u k t).length ≤ r)
    (hs : ∀ u k, (∑ j, k j) ≤ J → ((support u k).card : ℝ) ≤ C)
    (hc : jointEnvelope (K:=F) (fun z => ∃ u k, (∑ j, k j) ≤ J ∧ ∃ t ∈ support u k, coeff u k t = z) H)
    (hx : jointEnvelope (K:=F) (fun z => ∃ i, x i = z) B) :
    ∃ (f : FinitePlace F → ℝ) (a : InfinitePlace F → ℝ),
      (∀ v, 0 ≤ f v) ∧ (∀ v, 0 ≤ a v) ∧
      (∀ v : FinitePlace F, jinPureBounds support coeff words x J v (Real.exp (f v)) false) ∧
      (∀ v : InfinitePlace F, jinPureBounds support coeff words x J
        (fun z => ‖v.embedding z‖) (Real.exp (a v)) true) ∧
      ∀ s, coefficientCost s f a ≤ H + B * r + Real.log C := by
  obtain ⟨f,a,hf,ha,cf,ca,cc⟩ := hc
  obtain ⟨g,b,hg,hb,xf,xa,xc⟩ := hx
  refine ⟨fun v => f v + g v * r, fun v => a v + b v * r + Real.log C,
    fun v => add_nonneg (hf v) (mul_nonneg (hg v) (by positivity)),
    fun v => add_nonneg (add_nonneg (ha v) (mul_nonneg (hb v) (by positivity))) (Real.log_nonneg hC), ?_, ?_, ?_⟩
  · intro v
    refine ⟨r, Real.exp (g v), Real.exp (f v), Real.one_le_exp (hg v), (Real.exp_pos _).le,
      fun w => xf v _ ⟨w,rfl⟩, ?_⟩
    intro u k hk
    refine ⟨fun t ht => ⟨cf v _ ⟨u,k,hk,t,ht,rfl⟩, hl u k hk t ht⟩, ?_⟩
    simp [Real.exp_add,mul_comm (g v) (r : ℝ),Real.exp_nat_mul]
  · intro v
    refine ⟨r, Real.exp (b v), Real.exp (a v), Real.one_le_exp (hb v), (Real.exp_pos _).le,
      fun w => xa v _ ⟨w,rfl⟩, ?_⟩
    intro u k hk
    refine ⟨fun t ht => ⟨ca v _ ⟨u,k,hk,t,ht,rfl⟩, hl u k hk t ht⟩, ?_⟩
    rw [Real.exp_add,Real.exp_log (zero_lt_one.trans_le hC),Real.exp_add,
      mul_comm (b v) (r : ℝ),Real.exp_nat_mul,mul_comm _ C]
    exact mul_le_mul_of_nonneg_right (hs u k hk) (by positivity)
  · intro s
    have hcost : coefficientCost s (fun v => f v + g v * r)
        (fun v => a v + b v * r + Real.log C) =
        coefficientCost s f a + coefficientCost s g b * r + Real.log C := by
      have hscale : coefficientCost s (fun v => g v * r) (fun v => b v * r) =
          coefficientCost s g b * r := by
        simp only [coefficientCost, add_mul, Finset.sum_mul, div_mul_eq_mul_div, mul_assoc]
      rw [← hscale, ← coefficientCost_add]
      simp only [coefficientCost, mul_add, Finset.sum_add_distrib, ← Finset.sum_mul,
        infinite_weight_normalized, one_mul, add_assoc]
    rw [hcost]
    exact add_le_add (add_le_add (cc s) (mul_le_mul_of_nonneg_right (xc s) (by positivity))) le_rfl
#print axioms guardPurePrice
end Q484.HeightGrid
