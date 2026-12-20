import Q484.CrystalFull.JointWindowWave

namespace Q484.CrystalFull
open Q484.Scales Q484.Smooth Filter

theorem joint_loss_ratio {a b c r N H L slots M : ℕ} {ρ : ℝ}
    (hn : 0 < N) (hm : 0 < M) (hc : 1 ≤ c) (hl : H*L ≤ M)
    (hr : ((a:ℝ)+b)/N + (c:ℝ)*(((r+H*(slots-L):ℕ):ℝ)/M) ≤ ρ/M) :
    ((H*(L*a+(slots-L)*N)+M*b+c*r*N:ℕ):ℝ) ≤ ρ*N := by
  have he : H*(L*a+(slots-L)*N)+M*b+c*r*N ≤
      M*(a+b)+c*(r+H*(slots-L))*N := by
    have h₁ := Nat.mul_le_mul_right a hl
    have h₂ := Nat.mul_le_mul_right (H*(slots-L)*N) hc
    rw [one_mul] at h₂
    nlinarith only [h₁,h₂]
  refine (Nat.cast_le.mpr he).trans ?_
  push_cast at hr ⊢
  have hn' : (0:ℝ) < N := by exact_mod_cast hn
  have hm' : (0:ℝ) < M := by exact_mod_cast hm
  field_simp at hr
  linarith only [hr]

theorem joint_physical_window {m D : ℕ → ℕ} (h : PaperScale m D) {k : ℕ} (hk : 2 ≤ k) :
    ∀ᶠ i in atTop, ∀ n : ℕ, ∀ t : Fin (n * gridS k (m i)) × Bool, ∀ u : ℤ,
      |u| ≤ (2 : ℤ)^waveBit t * ⌊gridY (m i)^3/2⌋₊ →
      u.natAbs < (m i)^k ∧
      ∀ H L slots M r : ℕ, 0 < M → H*L ≤ M →
      (((r+H*(slots-L):ℕ):ℝ)/M) ≤ (smoothR (m i)^18)⁻¹ →
      ((H*(L*u.natAbs+(slots-L)*(m i)^k)+k*(M*(2^k*(k*m i)))+
        k*(3*2^k)*r*(m i)^k:ℕ):ℝ) ≤ ((M:ℝ)/smoothR (m i)^10)*((m i ^ k : ℕ):ℝ) := by
  filter_upwards [joint_wave_window h hk] with i hw
  intro n t u hu
  obtain ⟨ha,hr⟩ := hw n t u hu
  refine ⟨ha,?_⟩
  intro H L slots M r hm hl hratio
  have hc : 1 ≤ k*(3*2^k) := by
    have hk' : 0 < k := by omega
    exact Nat.succ_le_of_lt (by positivity)
  rw [mul_left_comm k M]
  apply joint_loss_ratio ((Nat.zero_le _).trans_lt ha) hm hc hl
  simpa only [Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat] using hr _ _ hm hratio

end Q484.CrystalFull


