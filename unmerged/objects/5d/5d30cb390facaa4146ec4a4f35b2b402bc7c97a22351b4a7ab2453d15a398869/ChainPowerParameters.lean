import Q484.SingleCrystal.ChainPowerWindow
namespace Q484.JointCrystal
open Filter Q484.Scales
set_option maxHeartbeats 2300000
theorem curve_power_parameters {m D : ℕ → ℕ} (scale : PaperScale m D)
    {k : ℕ} (hk : 0 < k) {ε : ℝ} (he : 0 < ε) (A d M c₀ T cap : ℕ) :
    ∃ c : ℕ, T ≤ c ∧ M*3 ≤ c ∧ ∀ᶠ i in atTop,
    let N := m i ^ k
    let P := ⌈smoothR (m i)^31⌉₊^2
    ∃ q : ℕ, 0 < q ∧ c ≤ P ∧ 3*(P.choose 2*(T*cap)) < N^2 ∧ 3*(P*P) < N^2 ∧
      (∀ t : ℕ, t ≤ N^A → 3*((t*N^d)*P.choose c) < q^c) ∧
      3*(2*c₀)*(q*M) ≤ N^2 ∧ q*M*3 ≤ ⌊(N:ℝ)^ε⌋₊ := by
  obtain ⟨B,hB⟩ := curve_power_window scale hk he (4+M*3+3*(2*c₀)+T*cap)
  let c := T+M*3+B*(A+d)+1
  refine ⟨c,by unfold c; omega,by unfold c; omega,?_⟩
  filter_upwards [hB,(smooth_top.comp scale.m_top).eventually (eventually_ge_atTop ((c:ℝ)+1))] with i hi hR
  obtain ⟨z,hz,hP,hN,he',hn⟩ := hi
  intro N P
  have hz' : 3 < z := by omega
  have h1 : 1 ≤ smoothR (m i) := Real.one_le_rpow (by norm_num) (sq_nonneg _)
  have hc : c ≤ ⌈smoothR (m i)^31⌉₊ := by
    apply Nat.cast_le (α:=ℝ) |>.mp
    exact le_trans (by simpa only [Function.comp_apply] using
      (le_trans (le_add_of_nonneg_right (by norm_num : (0:ℝ) ≤ 1)) hR))
      ((le_self_pow₀ h1 (by decide : 31 ≠ 0)).trans (Nat.le_ceil _))
  have hZ : z^4 < N^2 := by
    have h : 1 < z^4 := one_lt_pow₀ (by omega) (by decide)
    change z^4 ≤ N at hN
    nlinarith
  refine ⟨z^2,by positivity,hc.trans (by unfold P; nlinarith),?_,?_,
    fun t ht => curve_power_count hz' hP hn ht (by unfold c; omega),
    curve_power_tests hz' (by omega) (by omega) hN he'⟩
  · calc
      _ ≤ z*(z^2*z) := Nat.mul_le_mul (by omega)
          (Nat.mul_le_mul ((Nat.choose_le_pow P 2).trans (Nat.pow_le_pow_left hP _)) (by omega))
      _ = z^4 := by ring
      _ < _ := hZ
  · calc
      _ ≤ z*(z*z) := Nat.mul_le_mul (by omega) (Nat.mul_le_mul hP hP)
      _ = z^3 := by ring
      _ ≤ z^4 := Nat.pow_le_pow_right (by omega) (by decide)
      _ < _ := hZ
#print axioms curve_power_parameters
end Q484.JointCrystal
