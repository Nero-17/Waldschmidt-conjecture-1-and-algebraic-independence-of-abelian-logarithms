import Q484.HeightFull.ChartSlopeIndependent

namespace Q484.HeightGrid
open Q484.Height Q484.Mixed Q484.Signed Filter Topology NormedSpace
noncomputable section
variable {K : Type} [NontriviallyNormedField K] [CharZero K] [CompleteSpace K]
    (p : ℕ) [hp : Fact p.Prime] [NormedAlgebra ℚ_[p] K]

theorem fibre_power_base {a : ℕ → K} {L : K}
    (h : Tendsto (fun n : ℕ => (a n - 1)/(p:K)^n) atTop (𝓝 L)) :
    Tendsto a atTop (𝓝 1) := by
  have hn : ‖(p : K)‖ < 1 := by
    rw [← map_natCast (algebraMap ℚ_[p] K) p,norm_algebraMap']
    exact Padic.norm_p_lt_one
  have e := (h.mul (tendsto_pow_atTop_nhds_zero_of_norm_lt_one hn)).add_const 1
  rw [mul_zero,zero_add] at e
  exact e.congr' (Eventually.of_forall fun n => by
    rw [div_mul_cancel₀ _ (pow_ne_zero n (Nat.cast_ne_zero.mpr hp.out.ne_zero)),sub_add_cancel])

theorem fibre_power_unique (g : Kˣ →* Multiplicative K)
    (hg : NormalizedLog p (RingHom.id K) g) (a L : K)
    (h : Tendsto (fun n : ℕ => (a^(p^n : ℕ)-1)/(p:K)^n) atTop (𝓝 L)) :
    L = bernardiUpperLog g a := by
  letI : IsUltrametricDist K := IsUltrametricDist.of_normedAlgebra ℚ_[p]
  have hn : ‖(p : K)‖ < 1 := by
    rw [← map_natCast (algebraMap ℚ_[p] K) p,norm_algebraMap']
    exact Padic.norm_p_lt_one
  have t := fibre_power_base p (a := fun n => a^(p^n : ℕ)) h
  obtain ⟨k,hk,ha⟩ := ((t.eventually (fibre_log_near_one p g hg)).and
    (t.eventually_ne one_ne_zero)).exists
  have nz : a ≠ 0 := by
    intro he
    exact ha (by rw [he,zero_pow (pow_pos hp.out.pos k).ne'])
  have hpow (m : ℕ) : bernardiUpperLog g (a^m) = (m:K)*bernardiUpperLog g a := by
    induction m with
    | zero => simp [bernardiUpperLog]
    | succ m ih =>
      rw [pow_succ,bernardiUpperLog_mul g _ _ (pow_ne_zero m nz) nz,ih,Nat.cast_succ,
        add_mul,one_mul]
  have lim := exp_power_limit hp.out hn hk.2
  rw [hk.1,hpow] at lim
  apply mul_left_cancel₀ (pow_ne_zero k (Nat.cast_ne_zero.mpr hp.out.ne_zero) : (p:K)^k ≠ 0)
  rw [Nat.cast_pow] at lim
  refine tendsto_nhds_unique ?_ lim
  have add : Tendsto (fun n : ℕ => k+n) atTop atTop :=
    tendsto_atTop_mono (fun n => Nat.le_add_left n k) tendsto_id
  refine ((h.comp add).const_mul ((p:K)^k)).congr' (Eventually.of_forall fun n => ?_)
  simp only [Function.comp_apply,pow_add,pow_mul]
  have hnz : (p:K) ≠ 0 := Nat.cast_ne_zero.mpr hp.out.ne_zero
  field_simp

theorem fibre_product_unique (g : Kˣ →* Multiplicative K)
    (hg : NormalizedLog p (RingHom.id K) g) (a L M : K) (b : ℕ → K)
    (hb : Tendsto (fun n : ℕ => (b n-1)/(p:K)^n) atTop (𝓝 M))
    (h : Tendsto (fun n : ℕ => (a^(p^n : ℕ)*b n-1)/(p:K)^n) atTop (𝓝 L)) :
    L = bernardiUpperLog g a + M := by
  have t := fibre_power_base p hb
  have e := (h.sub hb).div t one_ne_zero
  rw [div_one] at e
  apply sub_eq_iff_eq_add.mp
  apply fibre_power_unique p g hg
  refine e.congr' ?_
  filter_upwards [t.eventually_ne one_ne_zero] with n hn
  simp only [Pi.div_apply,Pi.sub_apply]
  have hnz : (p:K) ≠ 0 := Nat.cast_ne_zero.mpr hp.out.ne_zero
  field_simp
  <;> ring

end
end Q484.HeightGrid

