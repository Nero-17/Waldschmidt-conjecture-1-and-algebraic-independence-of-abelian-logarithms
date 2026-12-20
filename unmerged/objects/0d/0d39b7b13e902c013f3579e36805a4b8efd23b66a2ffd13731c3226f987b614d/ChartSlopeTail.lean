import Q484.HeightFull.ChartSlopeIndependent
namespace Q484.HeightGrid
open Q484.Height Q484.Mixed Q484.Signed Filter Topology NormedSpace
noncomputable section

variable {K : Type} [NontriviallyNormedField K] [CharZero K] [CompleteSpace K]
    (p : ℕ) [hp : Fact p.Prime] [NormedAlgebra ℚ_[p] K]


private theorem log_tail_pow (g : Kˣ →* Multiplicative K) {r : K} (hr : r ≠ 0) (m : ℕ)
    (hm : 0 < m) : bernardiUpperLog g (r^m) = (m : K) * bernardiUpperLog g r := by
  induction m,hm using Nat.le_induction with
  | base => simp
  | succ n hn ih =>
    rw [pow_succ,bernardiUpperLog_mul g _ _ (pow_ne_zero _ hr) hr,ih,Nat.cast_succ,
      add_mul,one_mul]

theorem fibre_tail_identify (g : Kˣ →* Multiplicative K)
    (hg : NormalizedLog p (RingHom.id K) g)
    (S U : K → K) (q z chi r L : K)
    (hS : HasDerivAt S (chi * S q) q) (hq : S q ≠ 0)
    (hU : HasDerivAt U 0 0) (hu : U 0 = 1)
    (lim : Tendsto (fun n : ℕ =>
      (r ^ (p ^ n : ℕ) * (S ((p : K)^n * z + q) / (U ((p : K)^n * z) * S q)) - 1) /
      (p : K)^n) atTop (𝓝 L)) :
    L = bernardiUpperLog g r + chi*z := by
  have hn : ‖(p : K)‖ < 1 := by
    rw [← map_natCast (algebraMap ℚ_[p] K) p,norm_algebraMap']
    exact Padic.norm_p_lt_one
  have nz (n : ℕ) : (p : K)^n ≠ 0 := pow_ne_zero n (Nat.cast_ne_zero.mpr hp.out.ne_zero)
  have ht := tendsto_pow_atTop_nhds_zero_of_norm_lt_one hn
  let f := fun a : K => S (a*z+q) / (U (a*z)*S q)
  have hf : ContinuousAt f 0 := by
    have ds : ContinuousAt S (0*z+q) := by simpa using hS.continuousAt
    have du : ContinuousAt U (0*z) := by simpa using hU.continuousAt
    exact (ds.comp ((continuousAt_id.mul_const z).add_const q)).div
      ((du.comp (continuousAt_id.mul_const z)).mul_const (S q)) (by simp [hu,hq])
  have hf₀ : f 0 = 1 := by simp [f,hu,hq]
  have hft : Tendsto (fun n : ℕ => f ((p : K)^n)) atTop (𝓝 1) :=
    hf₀ ▸ hf.tendsto.comp ht
  have hrt : Tendsto (fun n : ℕ => r ^ (p^n : ℕ)) atTop (𝓝 1) := by
    have h := (((lim.mul ht).add_const 1).div hft one_ne_zero)
    rw [mul_zero,zero_add,div_one] at h
    refine h.congr' ?_
    filter_upwards [hft.eventually_ne one_ne_zero] with n hn'
    change ( (r ^ (p^n : ℕ) * f ((p:K)^n) - 1) / (p:K)^n * (p:K)^n + 1) /
        f ((p:K)^n) = _
    rw [div_mul_cancel₀ _ (nz n),sub_add_cancel,mul_div_cancel_right₀ _ hn']
  obtain ⟨k,hk,hkn⟩ := ((hrt.eventually (fibre_log_near_one p g hg)).and
    (hrt.eventually_ne one_ne_zero)).exists
  have hr : r ≠ 0 := by
    intro h
    exact hkn (h ▸ zero_pow (pow_pos hp.out.pos k).ne')
  have h := regularized_fibre_limit p S U q ((p:K)^k*z) chi _ hS hq hU hu hk.2
  have h' : Tendsto (fun n : ℕ =>
      ((r ^ (p^k : ℕ)) ^ (p^n : ℕ) * (S ((p:K)^n * ((p:K)^k*z) + q) /
        (U ((p:K)^n * ((p:K)^k*z)) * S q)) - 1) / (p:K)^n)
        atTop (𝓝 (L * (p:K)^k)) := by
    refine ((lim.comp (tendsto_add_atTop_nat k)).mul_const ((p:K)^k)).congr'
      (Eventually.of_forall fun n => ?_)
    simp only [Function.comp_apply,pow_add,← mul_assoc]
    rw [mul_comm (p^n : ℕ) (p^k),pow_mul r]
    field_simp [nz]
  rw [hk.1] at h
  have eq := tendsto_nhds_unique h' h
  rw [log_tail_pow g hr _ (pow_pos hp.out.pos _),Nat.cast_pow] at eq
  apply mul_right_cancel₀ (nz k)
  rw [eq]
  ring

end
end Q484.HeightGrid
