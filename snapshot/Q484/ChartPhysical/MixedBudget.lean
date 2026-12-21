import Q484.MixedFull.MarkedPowerRetained
import Q484.Smooth.SimplexMass

namespace Q484.ChartPhysical
open Filter Q484.Scales Q484.FourierCut Q484.Mixed Q484.Smooth MvPolynomial
open scoped Classical
set_option maxHeartbeats 2500000

theorem mixedBudgetMass {R P M W A X : ℝ} {D cut d₀ c : ℕ}
    (hr : 8 ≤ R) (hp : 1 ≤ P) (hm : 0 ≤ M) (hw : 1 ≤ W) (ha : 0 ≤ A)
    (hM : M ≤ (2:ℝ)^(P * R^d₀)) (hD : (D:ℝ) ≤ P * R^d₀)
    (hcut : (cut:ℝ) ≤ P * R^d₀) (hX : X ≤ 2 * (P * R^d₀))
    (hW : W ≤ (2:ℝ)^⌈R^c⌉₊) (hA : A ≤ (2:ℝ)^⌈R^c⌉₊) :
    M * W^D * (Real.exp X * A^cut) ≤ (2:ℝ)^⌈P * R ^ ((d₀+c+6:ℕ):ℝ)⌉₊ := by
  have hr1 : 1 ≤ R := by linarith
  have hR : 0 < R := by linarith
  have hP : 0 < P := by linarith
  have hl : 1/2 ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hlog : 0 < Real.log 2 := by linarith
  have hc : 1 ≤ R^c := one_le_pow₀ hr1
  have hceil : (⌈R^c⌉₊:ℝ) ≤ 2 * R^c := by
    linarith [Nat.ceil_lt_add_one (by positivity : 0 ≤ R^c)]
  have hpow (n : ℕ) (hn : (n:ℝ) ≤ P * R^d₀) :
      (n:ℝ) * ((⌈R^c⌉₊:ℝ) * Real.log 2) ≤ P * R^d₀ * (2 * R^c * Real.log 2) :=
    mul_le_mul hn (mul_le_mul_of_nonneg_right hceil hlog.le) (by positivity) (by positivity)
  refine le_trans (b := (2:ℝ)^(P * R^d₀) * ((2:ℝ)^⌈R^c⌉₊)^D *
    (Real.exp X * ((2:ℝ)^⌈R^c⌉₊)^cut)) ?_ ?_
  · have : 0 ≤ W := zero_le_one.trans hw
    gcongr
  apply (Real.log_le_log_iff (by positivity) (by positivity)).mp
  rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
    Real.log_mul (by positivity) (by positivity), Real.log_rpow (by norm_num : (0:ℝ) < 2)]
  simp only [Real.log_pow, Real.log_exp, Real.rpow_natCast]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (Nat.le_ceil (P * R^(d₀+c+6))) hlog.le)
  have h8 : 9 ≤ R^6 := by
    exact le_trans (by norm_num : (9:ℝ) ≤ 8^6) (by gcongr)
  have hbase := le_mul_of_one_le_right (show 0 ≤ P * R^d₀ * Real.log 2 by positivity) hc
  have hlin := mul_le_mul_of_nonneg_left hl (show 0 ≤ P * R^d₀ by positivity)
  rw [pow_add R (d₀+c) 6, pow_add R d₀ c]
  linarith only [hpow D hD, hpow cut hcut, hX, hbase, hlin,
    mul_le_mul_of_nonneg_left h8 (show 0 ≤ P * R^d₀ * R^c * Real.log 2 by positivity)]

theorem mixedBudget {m D : ℕ → ℕ} (scale : PaperScale m D)
    {α T : ℝ} (hα : 0 ≤ α) (hT : 0 ≤ T) {power : ℕ} (hp : 2 ≤ power)
    (d e d₀ c k b : ℕ) :
    ∀ᶠ i in atTop,
      let R := smoothR (m i)
      let P := precision α (m i) (D i)
      let H := ⌈P * R ^ ((d₀+c+6:ℕ):ℝ)⌉₊
      let s := ((d₀+c+6:ℕ):ℝ) + 1
      let q := ⌈P * R ^ (s + T + (k : ℝ) + 70)⌉₊
      let L := ⌈P * R ^ (s + T + (k : ℝ) + 70 + ((b:ℝ)+1) + 1)⌉₊
      let ρ := (R ^ ((b:ℝ)+1))⁻¹
      ∀ {F σ : Type} [Field F] (p : MvPolynomial σ F) (n cut J : ℕ)
        (η δ K W : ℝ) (Ω : Set (Fin d → ℝ)) (z : (Fin d → ℂ) → σ → ℂ)
        (s₀ L₀ : (Fin d → ℂ) →L[ℂ] ℂ) (u : ℂ) (v : Fin d → Fin d → ℂ),
        (∀ τ : F →+* ℂ, simplexMass (MvPolynomial.map τ p) ≤ (2:ℝ)^(P * R^d₀)) →
        p.totalDegree ≤ n → (n:ℝ) ≤ P * R^d₀ → (cut:ℝ) ≤ P * R^d₀ →
        ‖L₀‖ ≤ P * R^d₀ → 1 + ‖s₀‖ * ‖u‖ * (1+ρ) ≤ (2:ℝ)^⌈R^c⌉₊ →
        1 ≤ W → W ≤ (2:ℝ)^⌈R^c⌉₊ → generatorBalls z Ω η ρ W →
        J ≤ m i * ⌈R⌉₊ ^ (k+65) → ρ ≤ η → 0 < δ →
        (∀ y ∈ Ω, ∀ j, δ ≤ y j ∧ y j ≤ 1 - δ) →
        1 ≤ K → K ≤ (m i : ℝ)^e → 2 * Real.pi ≤ K →
        (∀ j, (∑ r, ‖v j r‖) * (2 * Real.pi) ≤ K) →
        0 < L ∧ 0 < ⌊R⌋₊ ∧ L * ⌊R⌋₊ ^ 40 ≤ m i ^ power ∧ L ≤ m i ^ 2 ∧
        ∀ τ : F →+* ℂ, retainedJets Ω η L H q J v
          (conjugatePolynomial τ p z * markedTorusSymbol s₀ L₀ u cut) := by
  filter_upwards [jet_chart_scale scale hα (show 0 ≤ ((d₀+c+6:ℕ):ℝ) + 1 by positivity)
      hT (show 0 ≤ (b:ℝ)+1 by positivity) hp d e k,
    (smooth_top.comp scale.m_top).eventually (eventually_ge_atTop 8),
    scale.m_top.eventually (eventually_ge_atTop 1), scale.D_top.eventually (eventually_ge_atTop 1)]
    with i hc hR hm hD
  intro R P H s q L ρ F σ inst p n cut J η δ K W Ω z s₀ L₀ u v hmass hn hd hcut hL hA
    hw hW hz hJ hη hδ hΩ hK hu hπ hv
  have hp' : 1 ≤ P := one_le_mul_of_one_le_of_one_le (by exact_mod_cast hm)
    (Real.one_le_rpow (by exact_mod_cast hD) (by positivity))
  have hr : 8 ≤ R := hR
  have hr' : 0 < R := by linarith
  have hb : 1 ≤ P * R ^ ((d₀+c+6:ℕ):ℝ) :=
    one_le_mul_of_one_le_of_one_le hp' (Real.one_le_rpow (by linarith) (by positivity))
  have hH : (H : ℝ) ≤ P * R ^ s := by
    refine (Nat.ceil_lt_add_one (zero_le_one.trans hb)).le.trans ?_
    unfold s
    rw [Real.rpow_add_one hr'.ne', ← mul_assoc]
    nlinarith
  obtain ⟨hl, hf, hg, hsq, hq, cost, hbq, hj⟩ := hc H J K η ρ hH hJ hK hu hη le_rfl
  refine ⟨hl, hf, hg, hsq, ?_⟩
  intro τ
  have hrho : 0 < ρ := by unfold ρ; positivity
  have hrho' : ρ ≤ 1 := inv_le_one_of_one_le₀ (Real.one_le_rpow (by linarith) (by positivity))
  have hx : ‖L₀‖ * (1 + ρ) ≤ 2 * (P * R^d₀) := by
    rw [mul_comm 2]
    exact mul_le_mul hL (by linarith) (by positivity) ((norm_nonneg _).trans hL)
  have hsum := hmass τ
  simp only [simplexMass, support_map_of_injective p τ.injective, coeff_map] at hsum
  exact markedPowerPolynomialRetainedJets τ p z s₀ L₀ u cut hn hw hz
    (mixedBudgetMass hr hp' (by positivity) hw (by positivity) hsum hd hcut hx hW hA)
    (hrho.trans_le hη) hrho hδ hΩ hl hK hq cost hbq hj v hπ hv

end Q484.ChartPhysical
