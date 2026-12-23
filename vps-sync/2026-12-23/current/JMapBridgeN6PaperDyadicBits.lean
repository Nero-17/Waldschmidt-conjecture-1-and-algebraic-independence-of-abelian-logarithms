import Q484.HeightComplex.Family
import Q484.HeightComplex.FamilyBits
import Q484.PositiveSection.LetterBits
import Q484.Scales.Simultaneous

namespace Q484.PackSeven
open Filter Q484.Scales Q484.Height Q484.PositiveSection MvPolynomial
set_option maxHeartbeats 2500000

private theorem n6BitsLower (C k w M : ℕ) (hM : (1 : ℝ) ≤ M)
    {R L : ℝ} (hr : 1 ≤ R) (hl : 1 ≤ L) (hlog : Real.log R ≤ L)
    (hlarge : 2*(C:ℝ)*(k+3*(w:ℝ))+3 ≤ L) :
    C*(M+1)*(k+w*⌈Real.logb 2 R⌉₊)+1+M/2+1 ≤ ⌈(M:ℝ)*L^2⌉₊ := by
  have half : 1 / 2 ≤ Real.log 2 := by
    have h := Real.log_le_sub_one_of_pos (show 0 < (2 : ℝ)⁻¹ by norm_num)
    rw [Real.log_inv] at h
    linarith
  have hp : 0 < Real.log 2 := by linarith
  have hc : (⌈Real.logb 2 R⌉₊ : ℝ) ≤ 3*L := by
    have hn : 0 ≤ Real.logb 2 R := div_nonneg (Real.log_nonneg hr) hp.le
    have hb : Real.logb 2 R ≤ 2*L := by
      rw [Real.logb,div_le_iff₀ hp]
      nlinarith
    exact (Nat.ceil_lt_add_one hn).le.trans (by linarith)
  have hk : (k:ℝ) + w*(⌈Real.logb 2 R⌉₊ : ℝ) ≤ (k+3*(w:ℝ))*L := by
    nlinarith [mul_le_mul_of_nonneg_left hc (Nat.cast_nonneg (α := ℝ) w),
      mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg (α := ℝ) k)]
  have hm : ((M/2 : ℕ) : ℝ) ≤ M := by exact_mod_cast Nat.div_le_self M 2
  apply (Nat.cast_le (α := ℝ)).mp
  refine le_trans ?_ (Nat.le_ceil _)
  simp only [Nat.cast_add,Nat.cast_mul,Nat.cast_one]
  have hd : (C:ℝ)*(M+1)*(k+w*(⌈Real.logb 2 R⌉₊ : ℝ)) ≤
      C*(2*(M:ℝ))*((k+3*(w:ℝ))*L) := by
    gcongr
    linarith
  have ht := mul_le_mul_of_nonneg_right hlarge (show 0 ≤ (M:ℝ)*L by positivity)
  have hml := mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg (α := ℝ) M)
  linarith only [hd,ht,hm,hml,hM]

private theorem n6BitsUpper (m d : ℕ) {R L : ℝ} (hm : (1:ℝ) ≤ m)
    (hr : 2 ≤ R) (hu : 4*L^2 ≤ R) :
    (⌈(⌈(m:ℝ)*R^(d+1)⌉₊ : ℝ)*L^2⌉₊ : ℝ) ≤ (m:ℝ)*R^(d+3) := by
  let Y := (m:ℝ)*R^(d+1)
  have hr1 : 1 ≤ R := by linarith
  have hy : 1 ≤ Y := one_le_mul_of_one_le_of_one_le hm (one_le_pow₀ hr1)
  have hM : (⌈Y⌉₊:ℝ) ≤ 2*Y :=
    (Nat.ceil_lt_add_one (zero_le_one.trans hy)).le.trans (by linarith)
  have hround := (Nat.ceil_lt_add_one (show 0 ≤ (⌈Y⌉₊:ℝ)*L^2 by positivity)).le
  have hprod := mul_le_mul_of_nonneg_right hM (sq_nonneg L)
  have hr2 : 1 ≤ Y*R := one_le_mul_of_one_le_of_one_le hy hr1
  calc
    _ ≤ Y*R := by
      change (⌈(⌈Y⌉₊:ℝ)*L^2⌉₊:ℝ) ≤ Y*R
      have h2 : 2 ≤ Y*R := by nlinarith
      linarith only [hround,hprod,h2,mul_le_mul_of_nonneg_left hu (zero_le_one.trans hy)]
    _ ≤ Y*R*R := le_mul_of_one_le_right (zero_le_one.trans hr2) hr1
    _ = _ := by unfold Y; rw [pow_succ R (d+2),pow_succ R (d+1)]; ring

private theorem n6PaperBitsScale {m aux : ℕ → ℕ} (h : PaperScale m aux) (C k w d : ℕ) :
    ∀ᶠ j in atTop,
      let R := smoothR (m j)
      let M := ⌈(m j:ℝ)*R^(d+1)⌉₊
      let D := C*(M+1)
      let b := familyBits (m j) M
      1 ≤ R ∧ D*(k+w*⌈Real.logb 2 R⌉₊)+1+M/2+1 ≤ b ∧
        (b:ℝ) ≤ (m j:ℝ)*R^(d+3) := by
  have ht : Tendsto (fun j => Real.log (m j:ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.comp h.m_top)
  filter_upwards [ht.eventually (eventually_ge_atTop 1),
    ht.eventually (eventually_ge_atTop (2*(C:ℝ)*(k+3*(w:ℝ))+3)),
    (smooth_top.comp h.m_top).eventually (eventually_ge_atTop 2),
    h.m_top.eventually (eventually_ge_atTop 1),
    h.m_top.eventually (smooth_log_nat.def zero_lt_one),
    (h.U_R 1 1 zero_lt_one).def (by norm_num : (0:ℝ) < 1/16)]
      with j h1 hlarge hr hm hlog hu
  intro R M D b
  let L := Real.log (2*(m j:ℝ))
  have hr2 : 2 ≤ R := hr
  have hr1 : 1 ≤ R := by linarith
  have hm1 : (1:ℝ) ≤ m j := by exact_mod_cast hm
  have hpos : 0 < (m j:ℝ) := by linarith
  have hlow : 1 ≤ Real.log (m j:ℝ) := h1
  have htwo : Real.log 2 ≤ 1 := by
    linarith [Real.log_le_sub_one_of_pos (show (0:ℝ) < 2 by norm_num)]
  have htwo' : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hL : Real.log (m j:ℝ) ≤ L := Real.log_le_log hpos (by linarith)
  have hL' : L ≤ 2*Real.log (m j:ℝ) := by
    unfold L
    rw [Real.log_mul (by norm_num) hpos.ne']
    linarith
  have hRlog : Real.log R ≤ Real.log (m j:ℝ) := by
    change ‖Real.log R‖ ≤ 1 * ‖Real.log (m j:ℝ)‖ at hlog
    simpa only [Real.norm_eq_abs,one_mul,abs_of_nonneg (Real.log_nonneg hr1),
      abs_of_nonneg (Real.log_nonneg hm1)] using hlog
  have hM : (1:ℝ) ≤ M :=
    (one_le_mul_of_one_le_of_one_le hm1 (one_le_pow₀ hr1 (n := d+1))).trans (Nat.le_ceil _)
  refine ⟨hr1,n6BitsLower C k w M hM hr1 (hlow.trans hL) (hRlog.trans hL)
    (le_trans hlarge hL),?_⟩
  change ‖(auxU 1 (m j):ℝ)^(1:ℝ)‖ ≤ 1/16 * ‖R^(1:ℝ)‖ at hu
  simp only [Real.rpow_one, Real.norm_eq_abs, abs_of_nonneg (show (0:ℝ) ≤ (auxU 1 (m j):ℝ) from Nat.cast_nonneg _),
    abs_of_nonneg (zero_le_one.trans hr1)] at hu
  have hx : Real.log (m j:ℝ) ≤ Q484.Scales.X (m j) := by
    unfold Q484.Scales.X Real.logb
    rw [le_div_iff₀ htwo']
    exact mul_le_of_le_one_right (zero_le_one.trans hlow) htwo
  have hs : Real.log (m j:ℝ)^2 ≤ (auxU 1 (m j):ℝ) := by
    refine (pow_le_pow_left₀ (zero_le_one.trans hlow) hx 2).trans ?_
    exact (pow_le_pow_right₀ (hlow.trans hx) (by decide : 2 ≤ 10*1)).trans (Nat.le_ceil _)
  refine n6BitsUpper (m j) d (L := L) hm1 hr2 ?_
  linarith only [hu,hs,pow_le_pow_left₀ (zero_le_one.trans (hlow.trans hL)) hL' 2]

private theorem n6DyadicLoss {b t M : ℕ} (h : t+1+M/2+1 ≤ b) :
    2 / (2:ℝ)^b * 2^t ≤ (1/2:ℝ)^(M/2+1) := by
  rw [one_div,inv_pow,← one_div,div_mul_eq_mul_div,div_le_div_iff₀ (by positivity) (by positivity),
    one_mul,mul_comm (2:ℝ) (2^t),← pow_succ,← pow_add]
  exact pow_le_pow_right₀ (by norm_num) (by omega)

/- TeX 868. N6Dyadic calls n6PaperDyadicBits once after N6Taylor supplies
P and hP for the actual frequencies, and substitutes the Taylor coefficient
sum bound in the all-embedding inequality. N6Den must identify the same δ
and G, and discharge hz off the tubes with the fixed w. Specialize m,aux,h,
C,w,d,σ and ρ,i,hi to those data. Pass this q unchanged to N6Jet, using the
weighted estimate for Arch.jet_series_error and the error budget for the
interior estimate. No chart or Taylor identification is asserted here. -/
theorem n6PaperDyadicBits {m aux : ℕ → ℕ} (h : PaperScale m aux)
    (C w d : ℕ) (σ : Type*) [Fintype σ] :
    ∀ᶠ j in atTop,
      let R := smoothR (m j)
      let M := ⌈(m j:ℝ)*R^(d+1)⌉₊
      let D := C*(M+1)
      let b := familyBits (m j) M
      D*(Fintype.card σ+w*⌈Real.logb 2 R⌉₊)+1+M/2+1 ≤ b ∧
      (b:ℝ) ≤ (m j:ℝ)*R^(d+3) ∧
      2/(2:ℝ)^b * (((D:ℝ)+1)^Fintype.card σ * (R^w)^D) ≤ (1/2:ℝ)^(M/2+1) ∧
      ∀ {F ι : Type*} [Field F] (ρ : F →+* ℂ) (i : F), ρ i = Complex.I →
      ∀ P : ι → MvPolynomial σ ℂ, (∀ r, (P r).totalDegree ≤ D) →
      ∃ q : ι → MvPolynomial σ F, ∀ r,
        (q r).support ⊆ (P r).support ∧ (q r).totalDegree ≤ (P r).totalDegree ∧
        (∀ e, ∃ a c : ℤ, (2:F)^b * (q r).coeff e = (a:F) + (c:F)*i) ∧
        (∀ e, ‖ρ ((q r).coeff e) - (P r).coeff e‖ ≤ 2/(2:ℝ)^b) ∧
        (∀ τ : F →+* ℂ, (∑ e ∈ (q r).support, ‖τ ((q r).coeff e)‖) ≤
          (∑ e ∈ (P r).support, ‖(P r).coeff e‖) +
            (P r).support.card * (2/(2:ℝ)^b)) ∧
        (∀ W : (σ →₀ ℕ) → ℂ,
          ‖(∑ e ∈ (q r).support, ρ ((q r).coeff e) * W e) -
            ∑ e ∈ (P r).support, (P r).coeff e * W e‖ ≤
              2/(2:ℝ)^b * ∑ e ∈ (P r).support, ‖W e‖) ∧
        ∀ z : σ → ℂ, (∀ l, ‖z l‖ ≤ R^w) →
          ‖eval z (MvPolynomial.map ρ (q r)) - eval z (P r)‖ ≤ (1/2:ℝ)^(M/2+1) := by
  filter_upwards [n6PaperBitsScale h C (Fintype.card σ) w d] with j hj
  intro R M D b
  obtain ⟨hr,lo,hi⟩ := hj
  have hR : 1 ≤ R := hr
  have budget : 2/(2:ℝ)^b * (((D:ℝ)+1)^Fintype.card σ * (R^w)^D) ≤ (1/2:ℝ)^(M/2+1) :=
    (mul_le_mul_of_nonneg_left (letterBits hR D (Fintype.card σ) w)
      (show 0 ≤ 2/(2:ℝ)^b by positivity)).trans (n6DyadicLoss lo)
  refine ⟨lo,hi,budget,?_⟩
  intro F ι inst ρ i hi' P hP
  obtain ⟨q,hq⟩ := gaussianDyadic_polynomial_family ρ i hi' b P
  refine ⟨q,fun r => ?_⟩
  obtain ⟨supp,deg,den,err,_,mass,weighted,ev⟩ := hq r
  refine ⟨supp,deg,den,err,mass,weighted,?_⟩
  intro z hz
  refine (ev z).trans (le_trans (mul_le_mul_of_nonneg_left ?_ (by positivity)) budget)
  have hw : 1 ≤ R^w := one_le_pow₀ hR
  refine (Q484.Arch.support_monomial_mass (P r) z hw hz).trans ?_
  exact mul_le_mul
    (pow_le_pow_left₀ (by positivity) (add_le_add (Nat.cast_le.mpr (hP r)) le_rfl) _)
    (pow_le_pow_right₀ hw (hP r)) (pow_nonneg (zero_le_one.trans hw) _) (by positivity)

#print axioms n6PaperDyadicBits
end Q484.PackSeven
