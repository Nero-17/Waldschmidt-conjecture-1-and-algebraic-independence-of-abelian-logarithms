import Q484.HeightComplex.PointBudget
import Q484.HeightComplex.PointBases

namespace Q484.Height
open Filter Q484.Scales Q484.Smooth
open scoped Classical
set_option maxHeartbeats 3200000

theorem chosenStageBudget (d k p n u v : ℕ) (hk : 2 ≤ k) (hu : 41 ≤ u) :
    ∀ᶠ m : ℕ in atTop, ∀ [NeZero (m^k)] {D : ℕ} {P mass B C η ρ C₀ loss : ℝ},
    let R := smoothR m
    (m:ℝ) ≤ P → P * R^(u+v+50) ≤ (m:ℝ)^2 → ((u+v+50:ℕ):ℝ) ≤ C₀ →
    (D:ℝ) ≤ P*R^u → mass ≤ Real.exp (P*R^u) → 1 ≤ B → B ≤ (m:ℝ)^p →
    1 ≤ C → C ≤ (m:ℝ)^p → (R^v)⁻¹ ≤ ρ → (R^v)⁻¹ ≤ η → loss ≤ (u:ℝ) →
    let H := ⌈P*R^u*(R^2)^2⌉₊
    let bits := ⌈P*R^u*(R^2)^3⌉₊
    let ℓ := ⌈P*R^u*(R^2)^4*R^v⌉₊
    0 < ℓ ∧ ℓ ≤ m^2 ∧ ℓ*⌊R⌋₊^40 ≤ m^k ∧
    ((3*(ℓ*⌊R⌋₊^40):ℕ):ℝ) ≤ P*R^C₀ ∧
    (((D:ℝ)+1)^n * mass) * B^D ≤ (2:ℝ)^H ∧
    8 * ((bits : ℝ) / ρ + 2 * bits / η) ≤ ℓ ∧
    (2 : ℝ)^H * (C * (2 * (ℓ:ℝ)))^jetOrder m * (4 * (ℓ : ℝ) + 1)^d ≤ 2^bits ∧
    jetOrder m + d < bits ∧
    (Fintype.card (JetIndex d (jetOrder m) × Multiplicative (Fin d → ZMod (m^k))) : ℝ) *
      (1/2:ℝ)^bits ≤ (2:ℝ)^(-(P*R^loss)) ∧
    (2*(m:ℝ)^2+1)^d * 2^H ≤ (2:ℝ)^(P*R^C₀) := by
  filter_upwards [hpPointBases d k p, eventually_ge_atTop 1, eventually_ge_atTop n,
    eventually_ge_atTop d, smooth_top.eventually (eventually_ge_atTop 8)]
    with m base hm hn hd hr
  intro _ D P mass B C η ρ C₀ loss R hP hsize hC₀ hD ha hb hB hc hC hρ hη hloss H bits ℓ
  have hr8 : 8 ≤ R := hr
  have hr1 : 1 ≤ R := by linarith
  have rp : 0 < R := by linarith
  have hm1 : (1:ℝ) ≤ m := by exact_mod_cast hm
  have hp : 1 ≤ P := hm1.trans hP
  have pp : 0 < P := by linarith
  have hs : P ≤ P*R^u := le_mul_of_one_le_right pp.le (one_le_pow₀ hr1)
  have hsup : P*R^u ≤ (m:ℝ)^2 :=
    (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hr1 (by omega : u ≤ u+v+50)) pp.le).trans hsize
  have htop : P*R^(u+v+50) ≤ P*R^C₀ := by
    rw [← Real.rpow_natCast]
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hr1 hC₀) pp.le
  have hj : (jetOrder m:ℝ) ≤ P*R^u := by
    have he : (jetOrder m:ℝ) < (m:ℝ)*R^40+1 := Nat.ceil_lt_add_one (by positivity)
    have hj1 := one_le_mul_of_one_le_of_one_le hm1 (one_le_pow₀ hr1 (n:=40))
    calc
      _ ≤ (m:ℝ)*R^40*R := by nlinarith
      _ = (m:ℝ)*R^41 := by ring
      _ ≤ P*R^u := mul_le_mul hP (pow_le_pow_right₀ hr1 hu) (by positivity) pp.le
  have hfloor : 1 ≤ ⌊R⌋₊ := Nat.floor_pos.mpr hr1
  have hℓ : (ℓ:ℝ) ≤ 2*(P*R^u*(R^2)^4*R^v) := by
    have h1 : 1 ≤ P*R^u*(R^2)^4*R^v := one_le_mul_of_one_le_of_one_le
      (one_le_mul_of_one_le_of_one_le (hp.trans hs) (one_le_pow₀ (one_le_pow₀ hr1))) (one_le_pow₀ hr1)
    linarith [Nat.ceil_lt_add_one (by positivity : 0 ≤ P*R^u*(R^2)^4*R^v)]
  have hface : ((3*(ℓ*⌊R⌋₊^40):ℕ):ℝ) ≤ P*R^(u+v+50) := by
    push_cast
    calc
      _ ≤ 3*(2*(P*R^u*(R^2)^4*R^v)*R^40) := by
        have hf := Nat.floor_le rp.le
        gcongr
      _ = 6*(P*R^u*R^v*R^48) := by ring
      _ ≤ R^2*(P*R^u*R^v*R^48) := mul_le_mul_of_nonneg_right (by nlinarith) (by positivity)
      _ = _ := by rw [pow_add, pow_add]; ring
  have hnat : 3*(ℓ*⌊R⌋₊^40) ≤ m^2 := by exact_mod_cast hface.trans hsize
  have hgrid : ℓ*⌊R⌋₊^40 ≤ m^2 := by omega
  have hsmall : ℓ ≤ m^2 := (Nat.le_mul_of_pos_right _ (pow_pos hfloor 40)).trans hgrid
  have hDN : D ≤ m^2 := by exact_mod_cast hD.trans hsup
  have hJN : jetOrder m ≤ m^2 := by exact_mod_cast hj.trans hsup
  obtain ⟨hDb,hBb,hz,hmb,hCb,hℓb⟩ := base hDN hsmall hJN hB hC
  have hE : P*R^loss ≤ P*R^u*R^2 := by
    refine le_trans ?_ (le_mul_of_one_le_right (by positivity : 0 ≤ P*R^u) (one_le_pow₀ hr1))
    rw [← Real.rpow_natCast]
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hr1 hloss) pp.le
  have hY : P*R^u*(R^2)^3 ≤ P*R^C₀ := by
    refine le_trans ?_ htop
    rw [← pow_mul, mul_assoc, ← pow_add]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hr1 (by omega)) pp.le
  have hn' : (n:ℝ) ≤ P*R^u := (Nat.cast_le.mpr hn).trans (hP.trans hs)
  have hd' : (d:ℝ) ≤ P*R^u := (Nat.cast_le.mpr hd).trans (hP.trans hs)
  obtain ⟨hl,hMass,rest⟩ := hpPointBudget (r := R^2) (by nlinarith) (hp.trans hs)
    (one_le_pow₀ hr1) hD hn' hj hd' (le_refl _) hb hc hρ hη hE hY hDb hBb hz hmb hCb hℓb
  refine ⟨hl,hsmall,hgrid.trans (Nat.pow_le_pow_right hm hk),hface.trans htop,?_,rest⟩
  exact le_trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left ha (by positivity)) (pow_nonneg (by linarith : 0 ≤ B) D)) hMass

end Q484.Height

