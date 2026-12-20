import Q484.HeightFull.ChartLimit

namespace Q484.HeightGrid
open Q484.Height Q484.Mixed Q484.Signed Filter Topology NormedSpace
noncomputable section

theorem cocycle_ray {K : Type} [Field K] (H : K → K) (z : K) (y : ℕ → K)
    (nz : ∀ m : ℕ, 0 < m → H (m*z) ≠ 0)
    (step : ∀ m : ℕ, 0 < m → y (m+1) = y m * y 1 * poincareCocycle H (m*z) z) :
    ∀ m : ℕ, 0 < m → y m = (y 1 / H z)^m * H (m*z) := by
  have hz : H z ≠ 0 := by simpa using nz 1 Nat.one_pos
  intro m hm
  induction m,hm using Nat.le_induction with
  | base => simp [hz]
  | succ m hm ih =>
    rw [step m hm,ih,Nat.cast_succ,add_mul,one_mul,pow_succ]
    unfold poincareCocycle
    have h := nz m hm
    field_simp


variable {K : Type} [NontriviallyNormedField K] [CharZero K] [CompleteSpace K]
    (p : ℕ) [hp : Fact p.Prime] [NormedAlgebra ℚ_[p] K]

theorem fibre_log_near_one (g : Kˣ →* Multiplicative K)
    (hg : NormalizedLog p (RingHom.id K) g) :
    ∀ᶠ a : K in 𝓝 1, exp (bernardiUpperLog g a) = a ∧
      ‖bernardiUpperLog g a‖ₑ < (expSeries K K).radius := by
  obtain ⟨_,_,_,ho⟩ := padic_exp_local_inverse p K
  have h : ∀ᶠ w in 𝓝 (0 : K), bernardiUpperLog g (exp w) = w ∧
      ‖w‖ₑ < (expSeries K K).radius :=
    (bernardiUpperLog_exp p g hg).and (by
      simpa [Filter.Eventually, Metric.eball] using Metric.eball_mem_nhds (0 : K) (padic_exp_radius_pos p K))
  filter_upwards [ho _ h] with a ha
  obtain ⟨w,hw,rfl⟩ := ha
  exact ⟨congrArg exp hw.1,hw.1.symm ▸ hw.2⟩

theorem fibre_power_limit (g : Kˣ →* Multiplicative K)
    (hg : NormalizedLog p (RingHom.id K) g) :
    ∀ᶠ b in 𝓝 (1 : K), ∀ (S U : K → K) (q z chi s : K)
    (hS : HasDerivAt S (chi * S q) q) (hq : S q ≠ 0)
    (hU : HasDerivAt U 0 0) (hu : U 0 = 1)
    (hs : s ≠ 0) (hz : z ≠ 0) (hσ : ∀ x, S x = x * U x)
    (y : ℕ → K),
    let H := fun a => s * S (a+q) / (S a * S q)
    (∀ m : ℕ, 0 < m → H (m*z) ≠ 0) →
    (∀ m : ℕ, 0 < m → y (m+1) = y m * y 1 * poincareCocycle H (m*z) z) →
    y 1 / H z = b →
    Tendsto (fun n : ℕ => ((p : K)^n*z*y (p^n) / s - 1) / (p : K)^n)
      atTop (𝓝 (bernardiUpperLog g (y 1*S z*S q/(s*S (z+q))) + chi*z)) := by
  filter_upwards [fibre_log_near_one p g hg] with b hb
  intro S U q z chi s hS hq hU hu hs hz hσ y H nz step he
  have eq : y 1 * S z * S q / (s * S (z+q)) = b := by
    rw [← he]
    unfold H
    rw [div_div_eq_mul_div,mul_assoc (y 1)]
  rw [eq]
  refine (regularized_fibre_limit p S U q z chi _ hS hq hU hu hb.2).congr'
    (Eventually.of_forall fun n => ?_)
  simp only [hb.1,cocycle_ray H z y nz step _ (pow_pos hp.out.pos n),he,Nat.cast_pow]
  unfold H
  rw [hσ ((p : K)^n*z)]
  have hn : (p : K)^n ≠ 0 := pow_ne_zero n (Nat.cast_ne_zero.mpr hp.out.ne_zero)
  simp only [div_eq_mul_inv,mul_inv_rev]
  field_simp


end
end Q484.HeightGrid

