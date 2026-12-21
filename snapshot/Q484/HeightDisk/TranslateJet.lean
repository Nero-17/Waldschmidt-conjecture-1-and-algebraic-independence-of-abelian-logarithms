import Q484.HeightGrid.HJet

namespace Q484.HeightDisk
open Q484.HeightGrid

variable {K : Type*} [NormedField K]

noncomputable def jetShift (x : ℕ → K) (u : K) (n : ℕ) : K :=
  ∑' j : ℕ, x (n+j) / (j.factorial : K) * u^j

noncomputable def jetShiftB (b : ℕ → K) (u v : K) (n : ℕ) : K :=
  jetShift b u n + if n = 0 then v else 0

variable [CharZero K] [CompleteSpace K] [IsUltrametricDist K]

theorem jetShift_estimate (p : ℕ) [hp : Fact p.Prime] [NormedAlgebra ℚ_[p] K]
    {x : ℕ → K} {u : K} {d : ℕ}
    (hx : ∀ n : ℕ, ‖x n‖ ≤ ((p : ℝ)^3)^(n+d))
    (hu : ‖u‖ ≤ ((p : ℝ)^6)⁻¹) (n : ℕ) :
    Summable (fun j : ℕ => ‖x (n+j) / (j.factorial : K) * u^j‖) ∧
      ‖jetShift x u n‖ ≤ ((p : ℝ)^3)^(n+d) := by
  have hp1 : 1 < (p : ℝ) := by exact_mod_cast hp.out.one_lt
  have hp0 : 0 < (p : ℝ) := by linarith
  have ha : 1 ≤ (p : ℝ)^3 := one_le_pow₀ hp1.le
  have hq : 0 ≤ (p : ℝ)^3 / (p : ℝ)⁻¹ * ‖u‖ := by positivity
  have hlt : (p : ℝ)^3 / (p : ℝ)⁻¹ * ‖u‖ < 1 := by
    rw [div_inv_eq_mul]
    refine (mul_le_mul_of_nonneg_left hu (by positivity : 0 ≤ (p : ℝ)^3 * p)).trans_lt ?_
    rw [← pow_succ, ← div_eq_mul_inv, div_lt_one (by positivity)]
    exact pow_lt_pow_right₀ hp1 (by decide)
  have he (j : ℕ) :
      ‖x (n+j) / (j.factorial : K) * u^j‖ ≤
        ((p : ℝ)^3)^(n+d) * ((p : ℝ)^3 / (p : ℝ)⁻¹ * ‖u‖)^j := by
    rw [norm_mul, norm_pow, mul_pow, ← mul_assoc]
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    apply hJet_div_bound _ j (n+d) ha _ (inv_pos.mpr hp0) (hJet_factorial p K)
    simpa only [show n+j+d = j+(n+d) by omega] using hx (n+j)
  constructor
  · exact Summable.of_nonneg_of_le (fun _ => norm_nonneg _) he
      ((summable_geometric_of_lt_one hq hlt).mul_left _)
  · unfold jetShift
    apply IsUltrametricDist.norm_tsum_le_of_forall_le
    intro j
    exact (he j).trans (mul_le_of_le_one_right (by positivity) (pow_le_one₀ hq hlt.le))

theorem translateJet_bounds (p : ℕ) [hp : Fact p.Prime] [NormedAlgebra ℚ_[p] K]
    {x y b : ℕ → K} {g₂ u v : K} (jet : HJet x y b g₂)
    (hx : ‖x 0‖ ≤ (p : ℝ)^3) (hy : ‖y 0‖ ≤ ((p : ℝ)^3)^2)
    (hb : ‖b 0‖ ≤ (p : ℝ)^3) (hg : ‖g₂ / 2‖ ≤ ((p : ℝ)^3)^3)
    (hu : ‖u‖ ≤ ((p : ℝ)^6)⁻¹) (hv : ‖v‖ ≤ ((p : ℝ)^6)⁻¹) :
    (∀ n : ℕ, ‖jetShift x u n‖ ≤ ((p : ℝ)^3)^(n+1)) ∧
    (∀ n : ℕ, ‖jetShift y u n‖ ≤ ((p : ℝ)^3)^(n+2)) ∧
    ‖jetShiftB b u v 0‖ ≤ (p : ℝ)^3 := by
  have hp1 : 1 ≤ (p : ℝ) := by exact_mod_cast hp.out.one_le
  have ha : 1 ≤ (p : ℝ)^3 := one_le_pow₀ hp1
  have h := jet.bound ha hx hy hb hg
  refine ⟨fun n => (jetShift_estimate p (d := 1) (fun i => (h i).1) hu n).2,
    fun n => (jetShift_estimate p (d := 2) (fun i => (h i).2.1) hu n).2, ?_⟩
  rw [jetShiftB, if_pos rfl]
  apply (IsUltrametricDist.norm_add_le_max _ _).trans
  exact max_le (by simpa using
    (jetShift_estimate p (d := 1) (fun i => (h i).2.2) hu 0).2)
    (hv.trans ((inv_le_one_of_one_le₀ (one_le_pow₀ hp1)).trans ha))


private noncomputable def jprod (x y : ℕ → K) (n : ℕ) : K :=
  ∑ i ∈ Finset.range (n+1), (n.choose i : K) * (x i * y (n-i))

private theorem jprod_succ (x y : ℕ → K) (n : ℕ) :
    jprod x y (n+1) = jprod (fun i => x (i+1)) y n + jprod x (fun i => y (i+1)) n := by
  unfold jprod
  rw [Finset.sum_range_succ' (fun i => ((n+1).choose i : K) * (x i * y (n+1-i)))]
  rw [Finset.sum_range_succ' (fun i => (n.choose i : K) * (x i * y (n-i+1)))]
  rw [show (∑ i ∈ Finset.range n, (n.choose (i+1) : K) * (x (i+1) * y (n-(i+1)+1))) =
      ∑ i ∈ Finset.range (n+1), (n.choose (i+1) : K) * (x (i+1) * y (n-(i+1)+1)) by
        rw [Finset.sum_range_succ, Nat.choose_eq_zero_of_lt (Nat.lt_succ_self n),
          Nat.cast_zero, zero_mul, add_zero]]
  rw [← add_assoc, ← Finset.sum_add_distrib]
  congr 1
  · apply Finset.sum_congr rfl
    intro i hi
    rw [Nat.choose_succ_succ, Nat.cast_add, add_mul, Nat.add_sub_add_right]
    by_cases h : i < n
    · rw [show n-(i+1)+1 = n-i by omega]
    · rw [Nat.choose_eq_zero_of_lt (show n < i+1 by omega), Nat.cast_zero, zero_mul, zero_mul]
  · simp

private theorem jprod_translate (u : K) (n : ℕ) (x y : ℕ → K)
    (hx : ∀ m : ℕ, Summable (fun j : ℕ => ‖x (m+j) / (j.factorial : K) * u^j‖))
    (hy : ∀ m : ℕ, Summable (fun j : ℕ => ‖y (m+j) / (j.factorial : K) * u^j‖)) :
    HasSum (fun j : ℕ => jprod x y (n+j) / (j.factorial : K) * u^j)
      (jprod (jetShift x u) (jetShift y u) n) := by
  induction n generalizing x y with
  | zero =>
    have hx0 : Summable (fun j : ℕ => ‖x j / (j.factorial : K) * u^j‖) := by
      simpa only [zero_add] using hx 0
    have hy0 : Summable (fun j : ℕ => ‖y j / (j.factorial : K) * u^j‖) := by
      simpa only [zero_add] using hy 0
    rw [show jprod (jetShift x u) (jetShift y u) 0 =
        jetShift x u 0 * jetShift y u 0 by simp [jprod]]
    simp only [jetShift, zero_add]
    rw [tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm hx0 hy0]
    convert (summable_norm_sum_mul_antidiagonal_of_summable_norm hx0 hy0).of_norm.hasSum using 1
    funext j
    rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun i k => x i / (i.factorial : K) * u^i * (y k / (k.factorial : K) * u^k)),
      jprod, Finset.sum_div, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i hi
    have hij := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
    have hfac : (j.factorial : K) =
        (j.choose i : K) * (i.factorial : K) * ((j-i).factorial : K) := by
      exact_mod_cast (Nat.choose_mul_factorial_mul_factorial hij).symm
    have hi0 : (i.factorial : K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have hd0 : ((j-i).factorial : K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have hj0 : (j.factorial : K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    rw [show u^j = u^i * u^(j-i) by rw [← pow_add, Nat.add_sub_of_le hij]]
    field_simp
    rw [hfac]
    ring
  | succ n ih =>
    have ha := ih (fun i => x (i+1)) y
      (fun m => by simpa only [show ∀ j : ℕ, m+1+j = m+j+1 from fun j => by omega] using hx (m+1)) hy
    have hb := ih x (fun i => y (i+1)) hx
      (fun m => by simpa only [show ∀ j : ℕ, m+1+j = m+j+1 from fun j => by omega] using hy (m+1))
    have hd (f : ℕ → K) :
        jetShift (fun i => f (i+1)) u = fun i => jetShift f u (i+1) := by
      funext i
      unfold jetShift
      apply tsum_congr
      intro j
      rw [show i+1+j = i+j+1 by omega]
    rw [hd] at ha hb
    rw [jprod_succ]
    convert ha.add hb using 1
    funext j
    simp only [Pi.add_apply, Nat.succ_add, jprod_succ, add_div, add_mul]

theorem translateJet (p : ℕ) [hp : Fact p.Prime] [NormedAlgebra ℚ_[p] K]
    {x y b : ℕ → K} {g₂ u v : K} (jet : HJet x y b g₂)
    (hx : ‖x 0‖ ≤ (p : ℝ)^3) (hy : ‖y 0‖ ≤ ((p : ℝ)^3)^2)
    (hb : ‖b 0‖ ≤ (p : ℝ)^3) (hg : ‖g₂ / 2‖ ≤ ((p : ℝ)^3)^3)
    (hu : ‖u‖ ≤ ((p : ℝ)^6)⁻¹) (hv : ‖v‖ ≤ ((p : ℝ)^6)⁻¹) :
    HJet (jetShift x u) (jetShift y u) (jetShiftB b u v) g₂ ∧
    ‖jetShift x u 0‖ ≤ (p : ℝ)^3 ∧ ‖jetShift y u 0‖ ≤ ((p : ℝ)^3)^2 ∧
    ‖jetShiftB b u v 0‖ ≤ (p : ℝ)^3 := by
  obtain ⟨h₁,h₂,h₃⟩ := translateJet_bounds p jet hx hy hb hg hu hv
  refine ⟨?_, by simpa using h₁ 0, by simpa using h₂ 0, h₃⟩
  constructor
  · intro n
    unfold jetShift
    apply tsum_congr
    intro j
    rw [show n+1+j = n+j+1 by omega, jet.dx]
  · intro n
    have hp1 : 1 ≤ (p : ℝ) := by exact_mod_cast hp.out.one_le
    have h := jet.bound (show 1 ≤ (p : ℝ)^3 from one_le_pow₀ hp1) hx hy hb hg
    have hs := fun m => (jetShift_estimate p (d := 1) (fun i => (h i).1) hu m).1
    have hp' := (jprod_translate u n x x hs hs).mul_left (6 : K)
    have hc : HasSum (fun j : ℕ => if j = 0 then (if n = 0 then g₂ / 2 else 0) else 0)
        (if n = 0 then g₂ / 2 else 0) := hasSum_ite_eq 0 _
    unfold jetShift
    refine HasSum.tsum_eq ?_
    change HasSum _ (6 * jprod (jetShift x u) (jetShift x u) n - _)
    convert hp'.sub hc using 1
    funext j
    rw [show n+1+j = n+j+1 by omega, jet.dy]
    by_cases hj : j = 0
    · subst j
      simp [jprod]
    · simp only [Pi.sub_apply, show n+j ≠ 0 by omega, hj, if_false, sub_zero, jprod]
      ring
  · intro n
    rw [jetShiftB, if_neg (Nat.succ_ne_zero n), add_zero]
    unfold jetShift
    apply tsum_congr
    intro j
    rw [show n+1+j = n+j+1 by omega, jet.db]

#print axioms jetShift_estimate
#print axioms translateJet_bounds
#print axioms translateJet

end Q484.HeightDisk
