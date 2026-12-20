import Q484.MixedSlots.ThreeGridDSymbolN7
import Q484.Scales.Paper
namespace Q484.Crystal.NeroFirstCopy
open Q484.FourierCut Q484.Scales Q484.Main MvPolynomial Filter
open scoped Matrix Classical
set_option maxHeartbeats 2000000

theorem threeGridDSymbolScaleN7 {I J L : Type} [Fintype I] [Fintype J] [Field L] [Algebra L ℂ]
    {d : ℕ} (e : Coord I J ≃ Fin d) (D : Matrix (Fin d) (Fin d) ℂ)
    {m deg : ℕ → ℕ} (scale : PaperScale m deg) (ef : ℕ) (cGrid : ℝ) :
    ∀ᶠ n in atTop,
    let sz := ⌊(m n:ℝ)*(deg n:ℝ)^ef*(smoothR (m n))^cGrid⌋₊+1
    let dirCost := (m n:ℝ)^16
    1 ≤ dirCost ∧ 2 * Real.pi ≤ dirCost ∧
    ∀ x : Label I J × Fin 5 → Fin sz,
    let ev := eval₂Hom (algebraMap L ℂ) (fun a => (((x a).val : ℤ) : ℂ))
    let M := (D * (receivePolynomial e (receiveShears L)).map ev)ᵀ
    ∀ i, (∑ j, ‖symbolDirections M i j‖) * (2 * Real.pi) ≤ dirCost := by
  let B := ∑ a, ∑ b, ‖D a b‖
  have hB : 0 ≤ B := by unfold B; positivity
  have hd (a b : Fin d) : ‖D a b‖ ≤ B :=
    (Finset.single_le_sum (f:=fun j => ‖D a j‖) (fun _ _ => norm_nonneg _)
      (Finset.mem_univ b)).trans
      (Finset.single_le_sum (f:=fun i => ∑ j, ‖D i j‖)
        (fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _) (Finset.mem_univ a))
  have hdeg := (scale.D_m (ef:ℝ) (a:=1) zero_lt_one).def (show (0:ℝ) < 1 by norm_num)
  have hr := ((scale.R_D cGrid (a:=1) zero_lt_one).trans
    (scale.D_m 1 (a:=1) zero_lt_one)).def (show (0:ℝ) < 1 by norm_num)
  have top : Tendsto (fun n => (m n:ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp scale.m_top
  filter_upwards [hdeg,hr,top.eventually (eventually_ge_atTop 1),
    top.eventually (eventually_ge_atTop (2 * Real.pi)),
    top.eventually (eventually_ge_atTop ((d:ℝ) * (d * (B * (16 * 3^5)))))] with n he hR hm hp hc
  intro sz dirCost
  have hm0 : 0 ≤ (m n:ℝ) := Nat.cast_nonneg _
  have h16 : (m n:ℝ) ≤ dirCost := by
    unfold dirCost
    simpa only [pow_one] using (pow_le_pow_right₀ hm (show (1:ℕ) ≤ 16 by decide))
  refine ⟨hm.trans h16,hp.trans h16,?_⟩
  intro x ev M i
  have hpos := smoothR_pos (m n)
  have h1 : (deg n:ℝ)^ef ≤ (m n:ℝ) := by
    change ‖(deg n:ℝ)^(ef:ℝ)‖ ≤ 1 * ‖(m n:ℝ)^(1:ℝ)‖ at he
    simpa [Real.norm_eq_abs,abs_of_nonneg (pow_nonneg (Nat.cast_nonneg (deg n) : (0:ℝ) ≤ _) ef),
      abs_of_nonneg hm0] using he
  have h2 : smoothR (m n)^cGrid ≤ (m n:ℝ) := by
    change ‖smoothR (m n)^cGrid‖ ≤ 1 * ‖(m n:ℝ)^(1:ℝ)‖ at hR
    simpa [Real.norm_eq_abs,abs_of_nonneg (Real.rpow_nonneg hpos.le cGrid),
      abs_of_nonneg hm0] using hR
  have hs : (sz:ℝ)+1 ≤ 3 * (m n:ℝ)^3 := by
    have hf := Nat.floor_le (show 0 ≤ (m n:ℝ)*(deg n:ℝ)^ef*smoothR (m n)^cGrid by positivity)
    have hx : (m n:ℝ)*(deg n:ℝ)^ef*smoothR (m n)^cGrid ≤ (m n:ℝ)^3 := by
      calc
        _ ≤ (m n:ℝ)*(m n:ℝ)*(m n:ℝ) := by gcongr
        _ = _ := by ring
    unfold sz
    rw [Nat.cast_add,Nat.cast_one]
    have h3 : 1 ≤ (m n:ℝ)^3 := one_le_pow₀ hm
    linarith [hf.trans hx]
  refine (threeGridDSymbolN7 (L:=L) e D hd x i).trans ?_
  calc
    _ ≤ (d:ℝ) * (d * (B * (16 * (3 * (m n:ℝ)^3)^5))) := by gcongr
    _ = ((d:ℝ) * (d * (B * (16 * 3^5)))) * (m n:ℝ)^15 := by ring
    _ ≤ (m n:ℝ) * (m n:ℝ)^15 := mul_le_mul_of_nonneg_right hc (by positivity)
    _ = dirCost := by unfold dirCost; ring

#print axioms threeGridDSymbolScaleN7
end Q484.Crystal.NeroFirstCopy

