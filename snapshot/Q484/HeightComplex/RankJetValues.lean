import Q484.HeightComplex.RankJetRatio
import Q484.HeightDisk.LongUnits
import Q484.HeightDisk.ZetaSeries
import Q484.Height.BernardiDisc
namespace Q484.HeightDisk
open PowerSeries Q484.HeightGrid Q484.Signed
variable {K : Type} [NormedField K] [CharZero K] [CompleteSpace K] [IsUltrametricDist K]
set_option maxHeartbeats 2000000

private theorem rankJetEval {P : PowerSeries K} {w : K} {A : ℝ}
    (ha : 0 ≤ A) (h : ∀ n, ‖coeff n P‖ ≤ A^n) (hw : ‖w‖ * A < 1) :
    SeriesValue w P (hValue P w) ∧ SeriesValue w (derivative P) (hValue (derivative P) w) := by
  have hp : ∀ n, ‖coeff n P‖ ≤ 1*A^n := by simpa using h
  have hd (n : ℕ) : ‖coeff n (derivative P)‖ ≤ A*A^n := by
    rw [coeff_derivative,← Nat.cast_succ,norm_mul,mul_comm A,← pow_succ]
    exact (mul_le_of_le_one_right (norm_nonneg _) (IsUltrametricDist.norm_natCast_le_one K _)).trans (h _)
  have h₁ := sigma_absolute ha (a := fun n => coeff n P) hp hw
  have h₂ := sigma_absolute ha (a := fun n => coeff n (derivative P)) hd hw
  exact ⟨⟨h₁.of_norm.hasSum,h₁⟩,h₂.of_norm.hasSum,h₂⟩

theorem rankJetValues (p : ℕ) [hp : Fact p.Prime] [NormedAlgebra ℚ_[p] K]
    {x y b : ℕ → K} {g₂ w : K} (jet : HJet x y b g₂)
    (hx : ‖x 0‖ ≤ (p:ℝ)^3) (hy : ‖y 0‖ ≤ ((p:ℝ)^3)^2)
    (hb : ‖b 0‖ ≤ (p:ℝ)^3) (hg : ‖g₂ / 2‖ ≤ ((p:ℝ)^3)^3)
    (F : PowerSeries K) (hF : UnitBound (p:ℝ) F) (hs : UnitBound ((p:ℝ)^3) (sigmaSeries F))
    (hw : ‖w‖ ≤ ((p:ℝ)^6)⁻¹) :
    let S := X * sigmaSeries F
    let V := hExpSeries (hJetKernel x (b 0))
    SeriesValue w S (w*hValue (sigmaSeries F) w) ∧
    SeriesValue w V (hValue V w) ∧
    SeriesValue w (derivative S) (hValue (zetaSeries F) w * hValue (sigmaSeries F) w) ∧
    SeriesValue w (derivative V) (-jetShiftB b w 0 0 * hValue V w) := by
  intro S V
  have hp1 : 1 < (p:ℝ) := by exact_mod_cast hp.out.one_lt
  have small (n : ℕ) (hn : n < 6) : ‖w‖ * (p:ℝ)^n < 1 := by
    apply (mul_le_mul_of_nonneg_right hw (by positivity : 0 ≤ (p:ℝ)^n)).trans_lt
    rw [inv_mul_lt_iff₀ (by positivity),mul_one]
    exact pow_lt_pow_right₀ hp1 hn
  have hk := rankJetCoeff p x (b 0) (fun n => (jet.bound (one_le_pow₀ hp1.le) hx hy hb hg n).1) hb
  have hv := (sigmaExp_bound p _ _ (one_le_pow₀ hp1.le) (hJetKernel_zero x (b 0)) hk).2
  rw [← pow_succ] at hv
  have v := (rankJetEval (by positivity) hv (small 5 (by decide))).1
  have s := (rankJetEval (by positivity) hs.2 (small 3 (by decide))).1
  have t := (rankJetEval (by positivity) (sigmaLog_bound p F hF.2) (small 2 (by decide))).2
  have k := (rankJetEval (by positivity) hk (small 4 (by decide))).2
  have Xv : SeriesValue w X w := by simpa using SeriesValue.X_pow w 1
  have one : SeriesValue w 1 1 := by simpa using SeriesValue.X_pow w 0
  have zz := one.add (Xv.mul t)
  have zv : SeriesValue w (zetaSeries F) (hValue (zetaSeries F) w) := ⟨zz.1.summable.hasSum,zz.2⟩
  refine ⟨Xv.mul s,v,?_,?_⟩
  · have eq : derivative S = zetaSeries F * sigmaSeries F := by
      unfold S sigmaSeries zetaSeries
      rw [Derivation.leibniz,derivative_X,hExpSeries_derivative (sigmaLog_constantCoeff F)]
      simp only [smul_eq_mul]
      ring
    rw [eq]
    exact zv.mul s
  · have eq : hValue (derivative (hJetKernel x (b 0))) w = -jetShiftB b w 0 0 := by
      simp only [hValue,jetShiftB,jetShift,if_true,add_zero,zero_add,← tsum_neg]
      apply tsum_congr
      intro n
      rw [coeff_derivative,hJetKernel,coeff_mk]
      cases n with
      | zero => simp
      | succ n =>
        have hn : ((n+2 : ℕ) : K) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        change -(x n / ((n+2).factorial : K)) * (↑(n+1) + 1) * w^(n+1) =
          -(b (n+1) / ((n+1).factorial : K) * w^(n+1))
        rw [jet.db,Nat.factorial_succ (n+1),Nat.cast_mul,← Nat.cast_succ]
        have hf : ((n+1).factorial : K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
        field_simp
    rw [eq] at k
    unfold V
    rw [hExpSeries_derivative (hJetKernel_zero x (b 0)),mul_comm (hExpSeries _)]
    exact k.mul v
#print axioms rankJetValues
end Q484.HeightDisk
