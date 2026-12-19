import Q484.FourierCut.GridPhysical
import Q484.Readout.JetDet
import Q484.Readout.JetPeriod
import Q484.Mixed.Period
import Q484.Main.Orbit
import Q484.Scales.Paper

namespace Q484.QuantTheta
open Filter Q484.FourierCut Q484.Readout Q484.Mixed Q484.Main Q484.Scales
open scoped Matrix
local notation "ω" => (2 * Real.pi * Complex.I : ℂ)

private theorem jetEntryBound {ι : Type} [Fintype ι] [DecidableEq ι]
    (x : ι → ℤ) {B : ℝ} (hb : 1 ≤ B) (hx : ∀ i, |(x i : ℝ)| ≤ B)
    (r t : Letter ι) : ‖jetMatrix (fun i => (x i : ℂ)) r t‖ ≤ 2 * B := by
  have hs (i : Letter ι) : ‖(Pi.single t 1 : Letter ι → ℂ) i‖ ≤ 1 := by
    rw [Pi.single_apply]
    split <;> simp
  rw [jetMatrix, LinearMap.toMatrix'_apply]
  rcases r with (_ | i | ij)
  · exact (hs (.inl ())).trans (by linarith)
  · change ‖(Pi.single t 1 : Letter ι → ℂ) (.inr (.inl i)) +
      (Pi.single t 1 : Letter ι → ℂ) (.inl ()) * (-(x i : ℂ))‖ ≤ _
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, norm_neg, Complex.norm_intCast]
    have h := mul_le_mul (hs (.inl ())) (hx i) (abs_nonneg _) zero_le_one
    linarith [hs (.inr (.inl i))]
  · exact (hs (.inr (.inr ij))).trans (by linarith)

theorem pureDirectionScale {n l : ℕ} {T : Type} [Fintype T] [DecidableEq T]
    (ιe : Fin l ≃ Letter (Fin n ⊕ T)) (Ψ : Matrix (Fin n) (Fin n) ℂ)
    (a : ℕ) {m deg : ℕ → ℕ} (scale : PaperScale m deg) :
    ∀ᶠ j in atTop, ∀ x : Fin n ⊕ T → ℤ, (∀ i, |(x i : ℝ)| ≤ (m j : ℝ)^a) →
      let M := ((periodDiagonal ω (ω • period Ψ ω⁻¹) *
        jetMatrix (fun i => (x i : ℂ))).submatrix ιe ιe)ᵀ
      1 ≤ (m j : ℝ)^(a+1) ∧ 2 * Real.pi ≤ (m j : ℝ)^(a+1) ∧
      ∀ r, (∑ t, ‖symbolDirections M r t‖) * (2 * Real.pi) ≤ (m j : ℝ)^(a+1) := by
  let P := periodDiagonal ω (ω • period (T := T) Ψ ω⁻¹)
  have ht : Tendsto (fun j => (m j : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp scale.m_top
  filter_upwards [ht.eventually (eventually_ge_atTop 1),
    ht.eventually (eventually_ge_atTop (2 * Real.pi)),
    ht.eventually (eventually_ge_atTop (∑ t : Fin l, ∑ k, ‖P (ιe t) k‖ * 2))]
    with j hj hπ hP
  intro x hx M
  have hb := one_le_pow₀ hj (n := a)
  rw [pow_succ, mul_comm ((m j : ℝ)^a)]
  have hm := le_mul_of_one_le_right (Nat.cast_nonneg (α := ℝ) (m j)) hb
  refine ⟨hj.trans hm, hπ.trans hm, fun r => ?_⟩
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hP (pow_nonneg (Nat.cast_nonneg _) a))
  rw [Finset.sum_mul, Finset.sum_mul]
  refine Finset.sum_le_sum fun t _ => ?_
  have hp : 0 < 2 * Real.pi := by positivity
  rw [symbolDirections, norm_div, norm_mul, norm_mul, Complex.norm_I, mul_one,
    Complex.norm_real, Real.norm_eq_abs, abs_of_pos Real.pi_pos, Complex.norm_two,
    div_mul_cancel₀ _ hp.ne']
  change ‖(P * jetMatrix (fun i => (x i : ℂ))) (ιe t) (ιe r)‖ ≤ _
  rw [Matrix.mul_apply, Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ => ?_)
  rw [norm_mul, mul_assoc]
  exact mul_le_mul_of_nonneg_left (jetEntryBound x hb hx k (ιe r)) (norm_nonneg _)

end Q484.QuantTheta
