import Q484.HeightFull.HValueReceiveLaw
namespace Q484.HeightDisk
open Q484.HeightGrid
variable {K : Type} [NormedField K] [CharZero K] [CompleteSpace K] [IsUltrametricDist K]
set_option maxHeartbeats 1800000

omit [CharZero K] [CompleteSpace K] [IsUltrametricDist K] in
theorem jetShift_zero_xyz (x y b : ℕ → K) (v : K) :
    jetShift x 0 = x ∧ jetShift y 0 = y ∧ jetShiftB b 0 v 0 = b 0 + v := by
  simp [jetShiftB,jetShift_at_zero]

private theorem sum_diag (f : ℕ × ℕ → K) (h : Summable f) :
    ∑' i, ∑' j, f (i,j) = ∑' n : ℕ, ∑ ij ∈ Finset.HasAntidiagonal.antidiagonal n, f ij := by
  let e : (Σ n : ℕ, Finset.HasAntidiagonal.antidiagonal n) ≃ ℕ × ℕ :=
    Finset.HasAntidiagonal.sigmaAntidiagonalEquivProd
  rw [← h.tsum_prod,← e.tsum_eq f]
  refine (h.comp_injective e.injective).tsum_sigma.trans ?_
  apply tsum_congr
  intro n
  rw [tsum_fintype]
  exact Finset.sum_attach (Finset.HasAntidiagonal.antidiagonal n) f

private theorem major (p : ℕ) [hp : Fact p.Prime] [NormedAlgebra ℚ_[p] K]
    {u : K} (hu : ‖u‖ ≤ ((p:ℝ)^6)⁻¹) :
    Summable (fun j : ℕ => ((p:ℝ)^3)^j / ‖(j.factorial : K)‖ * ‖u‖^j) := by
  have hp1 : 1 < (p:ℝ) := by exact_mod_cast hp.out.one_lt
  have hp0 := zero_lt_one.trans hp1
  have hlt : (p:ℝ)^3 / (p:ℝ)⁻¹ * ‖u‖ < 1 := by
    rw [div_inv_eq_mul]
    refine (mul_le_mul_of_nonneg_left hu (by positivity : 0 ≤ (p : ℝ)^3 * p)).trans_lt ?_
    rw [← pow_succ, ← div_eq_mul_inv, div_lt_one (by positivity)]
    exact pow_lt_pow_right₀ hp1 (by decide)
  refine Summable.of_nonneg_of_le (fun _ => by positivity) ?_
    (summable_geometric_of_lt_one (by positivity) hlt)
  intro j
  rw [mul_pow,div_pow]
  exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_left (by positivity)
    (by positivity) (hJet_factorial p K j)) (by positivity)
#print axioms jetShift_zero_xyz


theorem jetShift_comp (p : ℕ) [hp : Fact p.Prime] [NormedAlgebra ℚ_[p] K]
    {x : ℕ → K} {u v : K} {d : ℕ}
    (hx : ∀ n, ‖x n‖ ≤ ((p:ℝ)^3)^(n+d))
    (hu : ‖u‖ ≤ ((p:ℝ)^6)⁻¹) (hv : ‖v‖ ≤ ((p:ℝ)^6)⁻¹) :
    jetShift (jetShift x u) v = jetShift x (u+v) := by
  funext n
  let f := fun ij : ℕ × ℕ =>
    x (n+ij.1+ij.2) / ij.2.factorial * u^ij.2 / ij.1.factorial * v^ij.1
  have h1 := (major p hv).abs
  have h2 := (major p hu).abs
  have hprod := summable_mul_of_summable_norm (R := ℝ) h1 h2
  have hf : Summable f := by
    apply Summable.of_norm
    refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) ?_
      (hprod.mul_left (((p:ℝ)^3)^(n+d)))
    rintro ⟨i,j⟩
    simp only [f,norm_mul,norm_div,norm_pow]
    have h := hx (n+i+j)
    rw [show n+i+j+d = n+d+i+j by omega,pow_add,pow_add] at h
    refine (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right h (norm_nonneg _))
        (by positivity)) (norm_nonneg _)) (by positivity)).trans ?_
    exact le_of_eq (by ring)
  unfold jetShift

  trans ∑' i, ∑' j, f (i,j)
  · apply tsum_congr
    intro i
    unfold f
    simp only [div_eq_mul_inv,tsum_mul_right]
  rw [sum_diag f hf]
  apply tsum_congr
  intro m
  rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => f (i,j)),
    add_comm u v,add_pow,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i hi
  have him := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
  have hfac : (m.factorial : K) =
      (m.choose i : K) * (i.factorial : K) * ((m-i).factorial : K) := by
    exact_mod_cast (Nat.choose_mul_factorial_mul_factorial him).symm
  have hi0 : (i.factorial : K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hd0 : ((m-i).factorial : K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hm0 : (m.factorial : K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  simp only [f,Nat.add_assoc,Nat.add_sub_of_le him]
  field_simp
  rw [hfac]
  ring
#print axioms jetShift_comp

theorem jetShiftB_comp (p : ℕ) [hp : Fact p.Prime] [NormedAlgebra ℚ_[p] K]
    {b : ℕ → K} {u v : K} (s t : K) {d : ℕ}
    (hb : ∀ n, ‖b n‖ ≤ ((p:ℝ)^3)^(n+d))
    (hu : ‖u‖ ≤ ((p:ℝ)^6)⁻¹) (hv : ‖v‖ ≤ ((p:ℝ)^6)⁻¹) :
    jetShiftB (jetShiftB b u s) v t = jetShiftB b (u+v) (s+t) := by
  have hu' : ∀ n, ‖jetShift b u n‖ ≤ ((p:ℝ)^3)^(n+d) :=
    fun n => (jetShift_estimate p hb hu n).2
  funext n
  have hh : jetShift (jetShiftB b u s) v n =
      jetShift (jetShift b u) v n + (if n = 0 then s else 0) := by
    have e : HasSum (fun j : ℕ => (if n+j = 0 then s else 0) / (j.factorial:K) * v^j)
        (if n = 0 then s else 0) := by
      convert hasSum_single (f := fun j : ℕ =>
        (if n+j = 0 then s else 0) / (j.factorial:K) * v^j) 0
        (fun j hj => by simp [hj]) using 1
      simp
    have ha := (jetShift_estimate p hu' hv n).1.of_norm.hasSum.add e
    simpa only [jetShift,jetShiftB,add_div,add_mul,Pi.add_apply] using ha.tsum_eq
  rw [jetShiftB,hh,jetShift_comp p hb hu hv,jetShiftB]
  split <;> simp [add_assoc]
#print axioms jetShiftB_comp
end Q484.HeightDisk
