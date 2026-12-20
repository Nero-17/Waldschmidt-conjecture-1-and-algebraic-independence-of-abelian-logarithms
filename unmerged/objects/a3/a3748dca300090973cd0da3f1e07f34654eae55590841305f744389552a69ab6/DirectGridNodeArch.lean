import Q484.Scales.Paper
import Q484.Scales.CriterionBudget
import Q484.HeightGrid.ArchMass

namespace Q484.HeightGrid.Direct
open Q484.Scales Q484.Criterion MvPolynomial Filter
set_option maxHeartbeats 1800000

theorem grid_node_arch {seq Δ : ℕ → ℕ} (scale : PaperScale seq Δ)
    (D₁ : ℕ) {cA E : ℝ} (hE : cA+1 ≤ E) :
    ∀ᶠ i in atTop, let m := seq i
    let ρ := smoothR m
    ∀ {F V Y : Type} [Field F] [CharZero F] [Fintype Y]
      {L deg : ℕ} {P₀ archM : ℝ}
      (σ : F →ₐ[ℚ] ℂ) (P : Y → MvPolynomial V F),
      1 ≤ L → L ≤ m^D₁ → 0 ≤ P₀ →
      (deg:ℝ) ≤ archM → archM ≤ P₀*ρ^cA →
      (∀ y, (P y).totalDegree ≤ deg) →
      (∑ y, nodeMass σ 1 (P y)) ≤ (2:ℝ)^archM →
      ∀ (x : V → Fin L) y,
        ‖σ (eval (fun j => gridNode F (x j)) (P y))‖ ≤ (2:ℝ)^(P₀*ρ^E) := by
  filter_upwards [scale.m_top.eventually (grid_size (by decide : 0 < 1) D₁),
    (scale.U_R 1 1 zero_lt_one).def (show (0:ℝ) < 1/2 by norm_num),
    (smooth_top.comp scale.m_top).eventually (eventually_ge_atTop 2)] with i hgrid hu hr
  intro m ρ F V Y _ _ _ L deg P₀ archM σ P hL hLen hP hd hA hdeg hmass x y
  have hr₂ : 2 ≤ ρ := hr
  have hr₁ : 1 ≤ ρ := by linarith
  have hr₀ : 0 < ρ := by linarith
  have hu' : (auxU 1 m:ℝ) ≤ 1/2*ρ := by
    simpa only [Real.rpow_one, Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) _),
      abs_of_pos (smoothR_pos _)] using hu
  have hm := (Finset.single_le_sum (f := fun z => nodeMass σ 1 (P z))
    (fun z _ => nodeMass_pos₀ σ 1 (P z)) (Finset.mem_univ y)).trans hmass
  have hl : (L:ℝ) ≤ (2:ℝ)^(auxU 1 m) := by exact_mod_cast hLen.trans hgrid
  refine (nodeMass_bound σ L (P y) x).trans ((nodeMass_scale σ L hL (P y) (hdeg y)).trans
    ((mul_le_mul hm (pow_le_pow_left₀ (by positivity) hl deg) (by positivity) (by positivity)).trans ?_))
  rw [← pow_mul, ← Real.rpow_natCast, Nat.cast_mul, ← Real.rpow_add (by norm_num : (0:ℝ)<2)]
  refine Real.rpow_le_rpow_of_exponent_le (by norm_num) (le_trans ?_
    (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hr₁ hE) hP))
  rw [Real.rpow_add hr₀, Real.rpow_one, ← mul_assoc]
  have h₁ := mul_le_mul_of_nonneg_left (hd.trans hA) (Nat.cast_nonneg (α:=ℝ) (auxU 1 m))
  have h₂ := mul_le_mul_of_nonneg_right (show 1+(auxU 1 m:ℝ) ≤ ρ by linarith)
    ((Nat.cast_nonneg (α:=ℝ) deg).trans (hd.trans hA))
  linarith only [hA, h₁, h₂]

#print axioms grid_node_arch
end Q484.HeightGrid.Direct
