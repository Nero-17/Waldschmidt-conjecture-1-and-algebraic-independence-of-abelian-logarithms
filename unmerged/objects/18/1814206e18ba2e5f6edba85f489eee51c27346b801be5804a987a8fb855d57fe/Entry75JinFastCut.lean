import Q484.JointCrystal.Entry75JinMarkedCut
namespace Q484.HeightGrid
open Q484.HeightDisk Q484.Tensor MvPolynomial
variable {K L V : Type} [NormedField K] [CharZero K] [NontriviallyNormedField L] [CharZero L]
    [CompleteSpace L] [IsUltrametricDist L]
set_option maxHeartbeats 2400000
theorem entry75JinFastCut (p : ℕ) [hp : Fact p.Prime] [NormedAlgebra ℚ_[p] L]
    (g : K →+* L) (x y b g₂ s : K) (i : V) (pt : V → L) (cut h : ℕ) (hh : 0 < h)
    (hx : ‖g x‖ ≤ (p:ℝ)^3) (hy : ‖g y‖ ≤ ((p:ℝ)^3)^2)
    (hb : ‖g b‖ ≤ (p:ℝ)^3) (hg : ‖g g₂ / 2‖ ≤ ((p:ℝ)^3)^3)
    (hq : ‖g s * pt i‖ ≤ ((p:ℝ)^(4+h))⁻¹) :
    localPair 1 ((((p:ℝ)^h)⁻¹)^(cut+1))
      ((p:L)^3 * jetShift (initialX (g x) (g y) (g b) (g g₂)) (g s * pt i) 0)
      (eval pt (MvPolynomial.map g (jetCut (jinMarkedLayer p x y b g₂ s i) cut))) := by
  obtain ⟨a,ax,ay,ab⟩ := initial_spec x y b g₂
  obtain ⟨d,dx,dy,db⟩ := initial_spec (g x) (g y) (g b) (g g₂)
  have eq (j : ℕ) : g (initialX x y b g₂ j) = initialX (g x) (g y) (g b) (g g₂) j :=
    ((a.transport g).uniq d (by simp [ax,dx]) (by simp [ay,dy]) (by simp [ab,db]) j).1
  let φ := (eval pt).comp (MvPolynomial.map g)
  let A := jinMarkedLayer p x y b g₂ s i
  let r := ((p:ℝ)^h)⁻¹
  have hp1 : 1 < (p:ℝ) := by exact_mod_cast hp.out.one_lt
  have hp0 := zero_lt_one.trans hp1
  have hr : 0 ≤ r := by unfold r; positivity
  have hr1 : r < 1 := inv_lt_one_of_one_lt₀ (one_lt_pow₀ hp1 hh.ne')
  have h3 : 1 ≤ (p:ℝ)^3 := one_le_pow₀ hp1.le
  have hnorm : ‖(p:L)‖ = (p:ℝ)⁻¹ := by
    rw [← map_natCast (algebraMap ℚ_[p] L) p, norm_algebraMap', Padic.norm_p]
  have ev (j : ℕ) : φ (A j) = (p:L)^3 *
      (initialX (g x) (g y) (g b) (g g₂) j / (j.factorial:L) * (g s * pt i)^j) := by
    simp [φ,A,jinMarkedLayer,eq,mul_assoc]
  have bound (j : ℕ) : ‖φ (A j)‖ ≤ 1 * r^j := by
    have bh := (d.bound h3 (by rw [dx]; exact hx) (by rw [dy]; exact hy) (by rw [db]; exact hb) hg j).1
    have dh := hJet_div_bound _ j 1 h3 bh (inv_pos.mpr hp0) (hJet_factorial p L)
    rw [ev,norm_mul,norm_pow,hnorm,norm_mul,norm_pow]
    refine (mul_le_mul_of_nonneg_left (mul_le_mul dh (pow_le_pow_left₀ (norm_nonneg _) hq j)
      (by positivity) (by positivity)) (by positivity)).trans ?_
    rw [mul_assoc,← mul_pow,← mul_assoc,pow_one,← mul_pow,inv_mul_cancel₀ hp0.ne',one_pow]
    have er : (p:ℝ)^3 / (p:ℝ)⁻¹ * ((p:ℝ)^(4+h))⁻¹ = r := by unfold r; rw [pow_add]; field_simp
    rw [er]
  have hs := ((summable_geometric_of_lt_one hr hr1).mul_left 1).of_norm_bounded bound
  have sum := hs.hasSum
  rw [show (∑' j, φ (A j)) = (p:L)^3 * jetShift (initialX (g x) (g y) (g b) (g g₂)) (g s * pt i) 0 by
    simp only [ev,jetShift,zero_add,tsum_mul_left]] at sum
  obtain ⟨he,hu⟩ := jetCut_error IsUltrametricDist.norm_add_le_max A φ cut 1 r zero_le_one hr hr1.le bound _ sum
  rw [one_mul] at he
  refine ⟨hu,?_,he⟩
  exact (show ∀ a b : L, ‖a‖ ≤ 1 → ‖a-b‖ ≤ r^(cut+1) → ‖b‖ ≤ 1 from by
    intro a b ha hab
    have h := IsUltrametricDist.norm_add_le_max a (-(a-b))
    rw [norm_neg,← sub_eq_add_neg,sub_sub_cancel] at h
    exact h.trans (max_le ha (hab.trans (pow_le_one₀ hr hr1.le)))) _ _ hu he
#print axioms entry75JinFastCut

theorem entry75JinFastBudget (p : ℕ) [hp : Fact p.Prime] (m : ℕ)
    (hm : 0 < m) (D H : ℝ) (hD : 1 ≤ D) (hH : H ≤ (m:ℝ)*D) :
    let h := ⌈41*D⌉₊
    0 < h ∧ (h:ℝ) ≤ 42*D ∧
    (2:ℝ)^H * (((p:ℝ)^h)⁻¹)^(m+1) ≤ (2:ℝ)^(-40*((m:ℝ)*D)) := by
  intro h
  have h2 : (2:ℝ) ≤ p := by exact_mod_cast hp.out.two_le
  have h4 : (2:ℝ)^h ≤ (p:ℝ)^h := pow_le_pow_left₀ (by norm_num) h2 _
  have hi : ((p:ℝ)^h)⁻¹ ≤ ((2:ℝ)^h)⁻¹ := by
    simpa only [one_div] using one_div_le_one_div_of_le (by positivity) h4
  have hlo : 41*D ≤ (h:ℝ) := Nat.le_ceil _
  have hhi : (h:ℝ) < 41*D+1 := Nat.ceil_lt_add_one (by positivity)
  refine ⟨Nat.ceil_pos.mpr (by positivity),by linarith,?_⟩
  refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hi (m+1)) (by positivity)).trans ?_
  rw [inv_pow,← pow_mul,← Real.rpow_natCast,← Real.rpow_neg (by norm_num : (0:ℝ) ≤ 2),
    ← Real.rpow_add (by norm_num : (0:ℝ)<2)]
  apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
  push_cast
  linarith [mul_le_mul_of_nonneg_right hlo (Nat.cast_nonneg m (α:=ℝ))]
#print axioms entry75JinFastBudget
end Q484.HeightGrid
