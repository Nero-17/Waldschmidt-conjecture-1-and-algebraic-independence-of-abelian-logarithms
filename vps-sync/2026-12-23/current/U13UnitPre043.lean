import JActualHeightMarkedLeading
import Mathlib.NumberTheory.Padics.PadicNumbers

namespace Q484.Height
theorem u13_unit_pre043 {p : ℕ} [Fact p.Prime]
    (q σ d : ℚ_[p] → ℚ_[p]) (t : ℚ_[p]) (ht : t ≠ 0)
    (hq : ‖q t - t‖ < ‖t‖)
    (hs : ‖σ (q t) - q t‖ < ‖q t‖)
    (hd : ∃ u : ℚ_[p], ‖u‖ = 1 ∧ d t = t * u) :
    d t ≠ 0 ∧ q t ≠ 0 ∧ σ (q t) ≠ 0 ∧
    (d t).valuation = t.valuation ∧ (q t).valuation = t.valuation ∧
    (σ (q t)).valuation = t.valuation ∧ (σ (q t) / d t).valuation = 0 := by
  obtain ⟨es,eq,nd,ns⟩ := actualMarkedLeading Padic.nonarchimedean t (q t) (d t) (σ (q t)) ht hq hs hd
  obtain ⟨u,hu,he⟩ := hd
  have ed : ‖d t‖ = ‖t‖ := by rw [he,norm_mul,hu,mul_one]
  have nq : q t ≠ 0 := norm_ne_zero_iff.mp (eq.trans_ne (norm_ne_zero_iff.mpr ht))
  have val {x : ℚ_[p]} (hx : x ≠ 0) (e : ‖x‖ = ‖t‖) : x.valuation = t.valuation := by
    have hp : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
    have hp1 : (p : ℝ) ≠ 1 := by exact_mod_cast (Fact.out : p.Prime).ne_one
    rwa [Padic.norm_eq_zpow_neg_valuation hx, Padic.norm_eq_zpow_neg_valuation ht,
      zpow_right_inj₀ hp hp1, neg_inj] at e
  refine ⟨nd,nq,ns,val nd ed,val nq eq,val ns (es.trans ed),?_⟩
  rw [div_eq_mul_inv, Padic.valuation_mul ns (inv_ne_zero nd), Padic.valuation_inv,
    val nd ed, val ns (es.trans ed), add_neg_cancel]
end Q484.Height
