import Q484.JointCrystal.Entry75JinLocalSlack
namespace Q484.HeightGrid
open Q484.Scales Filter

theorem entry75JinCutBound (p : ℕ) [hp : Fact p.Prime] {P H : ℝ}
    (hP : 1 ≤ P) (hH : H ≤ P) (n : ℕ) (hn : 21*P ≤ (n:ℝ)) :
    (2:ℝ)^H * ((((p:ℝ)^2)⁻¹)^(n+1)) ≤ (2:ℝ)^(-40*P) := by
  have h2 : (2:ℝ) ≤ p := by exact_mod_cast hp.out.two_le
  have h4 : (2:ℝ)^2 ≤ (p:ℝ)^2 := pow_le_pow_left₀ (by norm_num) h2 _
  refine (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (by positivity) (one_div_le_one_div_of_le (by norm_num : (0:ℝ)<2^2) h4
      |>.trans_eq (one_div _)) (n+1)) (by positivity)).trans ?_
  rw [inv_pow,← pow_mul,← Real.rpow_natCast,← Real.rpow_neg (by norm_num : (0:ℝ) ≤ 2),
    ← Real.rpow_add (by norm_num : (0:ℝ)<2)]
  apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
  push_cast
  linarith

theorem entry75JinCutPhase {seq deg : ℕ → ℕ} (scale : PaperScale seq deg)
    (k : ℕ) {α u r : ℝ} (ha : 0 < α) (hu : u+1 ≤ r) :
    ∀ᶠ i in atTop,
      let R := smoothR (seq i)
      let M := (seq i:ℝ)*R^u
      let P := precision α (seq i) (deg i)
      let cut := ⌈21*P⌉₊
      M*((k:ℝ)+1) ≤ (seq i:ℝ)*R^r ∧ M*k ≤ 40*(P-P/2) ∧
      1 ≤ P ∧ (cut:ℝ) ≤ 22*P ∧
      ∀ (p : ℕ) [Fact p.Prime] (H : ℝ), H + R^192 ≤ M →
      ∀ n ≥ cut, let δ := (((p:ℝ)^2)⁻¹)^((n:ℕ)+1)
      0 ≤ δ ∧ (2:ℝ)^H * δ ≤ (2:ℝ)^(-40*P) := by
  filter_upwards [entry75JinLocalSlack scale k ha hu,
    entry75JinLocalSlack scale 1 ha (show u+1 ≤ u+1 from le_rfl),
    scale.m_top.eventually (eventually_ge_atTop 1),
    scale.D_top.eventually (eventually_ge_atTop 1),
    (scale.R_D u (show 0 < 2*α by positivity)).bound (by norm_num : (0:ℝ)<1)]
    with i hs _ hm hd hR
  intro R M P cut
  have hP : 1 ≤ P := one_le_mul_of_one_le_of_one_le
    (by exact_mod_cast (show 1 ≤ seq i from hm)) (Real.one_le_rpow
      (by exact_mod_cast (show 1 ≤ deg i from hd)) (by positivity))
  have hM : M ≤ P := by
    apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
    simpa only [Real.norm_of_nonneg (Real.rpow_nonneg (smoothR_pos (seq i)).le _),
      Real.norm_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg (deg i)) _),one_mul] using hR
  refine ⟨hs.1,hs.2,hP,?_,?_⟩
  · have hl : (cut:ℝ) < 21*P+1 := Nat.ceil_lt_add_one (by linarith)
    linarith
  intro p _ H h n hn δ
  exact ⟨by unfold δ; positivity,entry75JinCutBound p hP
    ((le_add_of_nonneg_right (by positivity : 0 ≤ R^192)).trans (h.trans hM))
    n ((Nat.le_ceil _).trans (Nat.cast_le.mpr hn))⟩
#print axioms entry75JinCutPhase
end Q484.HeightGrid
