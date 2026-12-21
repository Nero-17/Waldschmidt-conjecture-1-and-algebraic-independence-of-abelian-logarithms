import Q484.SignedFull.EtaActualScale

namespace Q484.HeightGrid
open Q484.Scales Filter Real
set_option maxHeartbeats 2000000

theorem etaJointCost {P₀ ρ n p c l q₀ c₁ den : ℝ}
    {u q b fixed frame twice : ℕ}
    (hp₀ : 1 ≤ P₀) (hr : 8 ≤ ρ) (hn : 0 ≤ n)
    (ht : ((u^100:ℕ):ℝ) ≤ ρ)
    (hb : p ≤ P₀ * ρ^n)
    (hl : l*b ≤ P₀ * ρ^n)
    (hc : c ≤ P₀ * ρ^n)
    (hf : l*fixed ≤ P₀ * ρ^n)
    (hj : (c₁ + (q₀ + l * frame)) * twice ≤ P₀ * ρ^n)
    (hq : (q:ℝ) ≤ P₀ * ρ^n)
    (hd : den ≤ P₀ * ρ^n) :
    let J := p + l*b
    let A := 1 + max 0 (J + (c + l*fixed))
    let j := J + (c₁ + (q₀ + l * frame)) * twice
    let charge := 3 * max (q:ℝ) (((u^100:ℕ):ℝ) * den)
    (q:ℝ) ≤ charge / 3 ∧ ((u^100:ℕ):ℝ) * den ≤ charge / 3 ∧
    charge ≤ P₀ * ρ^(n+2) ∧ A ≤ P₀ * ρ^(n+2) ∧ j ≤ P₀ * ρ^(n+2) := by
  intro J A j charge
  have hr₁ : 1 ≤ ρ := by linarith
  have hr₀ : 0 < ρ := by linarith
  have hB : 1 ≤ P₀ * ρ^n := one_le_mul_of_one_le_of_one_le hp₀ (Real.one_le_rpow hr₁ hn)
  have hB₀ : 0 ≤ P₀ * ρ^n := zero_le_one.trans hB
  have hJ : J ≤ 2 * (P₀ * ρ^n) := by unfold J; linarith only [hb,hl]
  have hA : A ≤ 5 * (P₀ * ρ^n) := by
    unfold A
    rw [add_comm,← le_sub_iff_add_le]
    exact max_le (by linarith only [hB]) (by linarith only [hJ,hc,hf,hB])
  have hmax : max (q:ℝ) (((u^100:ℕ):ℝ) * den) ≤ ρ * (P₀ * ρ^n) :=
    max_le (hq.trans (le_mul_of_one_le_left hB₀ hr₁))
      ((mul_le_mul_of_nonneg_left hd (Nat.cast_nonneg _)).trans (mul_le_mul_of_nonneg_right ht hB₀))
  have he : P₀ * ρ^(n+2) = ρ * (ρ * (P₀ * ρ^n)) := by
    rw [Real.rpow_add hr₀,Real.rpow_two]; ring
  have h₁ := mul_le_mul_of_nonneg_right hr hB₀
  have h₂ := mul_le_mul_of_nonneg_right hr (mul_nonneg hr₀.le hB₀)
  unfold charge
  rw [he,show ∀ x : ℝ, 3 * x / 3 = x from fun x => by ring]
  refine ⟨le_max_left _ _,le_max_right _ _,?_,?_,?_⟩
  · linarith only [hmax,h₁,h₂,hB]
  · linarith only [hA,h₁,h₂,hB]
  · unfold j
    linarith only [hJ,hj,h₁,h₂,hB]

theorem retainedCostImpossible {R P cost loss z accuracy s : ℝ} {k b : ℕ}
    (hr : 2 ≤ R) (hp : 0 < P) (hs : 0 ≤ s)
    (hz : 41 ≤ z) (hcost : cost ≤ z) (he : 6*z+1 ≤ loss) :
    let ℓ := ⌈P * R ^ (s + (max (loss+3) accuracy + 4) + (k : ℝ) + 70 + ((b:ℝ)+1) + 1)⌉₊
    ¬ (((3 * (ℓ * ⌊R⌋₊ ^ 40) : ℕ) : ℝ) ≤ P*R^cost) := by
  intro ℓ h
  have hf : 1 ≤ ⌊R⌋₊ := Nat.le_floor (by norm_num; linarith)
  have hl : ℓ ≤ 3 * (ℓ * ⌊R⌋₊ ^ 40) :=
    (Nat.le_mul_of_pos_right _ (one_le_pow₀ hf)).trans (Nat.le_mul_of_pos_left _ (by decide))
  have ht : cost < s + (max (loss+3) accuracy + 4) + (k : ℝ) + 70 + ((b:ℝ)+1) + 1 := by
    linarith only [hs,hz,hcost,he,le_max_left (loss+3) accuracy,
      Nat.cast_nonneg (α := ℝ) k,Nat.cast_nonneg (α := ℝ) b]
  have hlt := mul_lt_mul_of_pos_left (Real.rpow_lt_rpow_of_exponent_lt
    (show 1 < R by linarith) ht) hp
  exact (not_lt_of_ge ((Nat.le_ceil _).trans ((Nat.cast_le.mpr hl).trans h))) hlt

end Q484.HeightGrid
