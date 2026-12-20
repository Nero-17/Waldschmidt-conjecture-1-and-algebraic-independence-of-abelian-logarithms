import Q484.HeightFull.ReceiveShiftPair
namespace Q484.HeightDisk
open PowerSeries Q484.HeightGrid
variable {K : Type} [NormedField K] [CharZero K] [IsUltrametricDist K] [CompleteSpace K]
set_option maxHeartbeats 2400000
theorem chosenTowerShiftInitial (p : ℕ) [hp : Fact p.Prime] [NormedAlgebra ℚ_[p] K]
    (A T : PowerSeries K) (a₁ b₂ : K)
    (hA : constantCoeff A = 1) (ha : ∀ n, ‖coeff n A‖ ≤ 1)
    (ht : UnitBound (p:ℝ) T) (ha₁ : coeff 1 A = -a₁)
    (ht₁ : coeff 1 T = -a₁ / 2) (hb₂ : ‖b₂‖ ≤ 1)
    (x y b g₂ q : K) (hx : ‖x‖ ≤ (p:ℝ)^3) (hy : ‖y‖ ≤ ((p:ℝ)^3)^2)
    (hb : ‖b‖ ≤ (p:ℝ)^3) (hg : ‖g₂ / 2‖ ≤ (p:ℝ)^3)
    (hq : ‖q‖ ≤ ((p:ℝ)^6)⁻¹) (hn : q ≠ 0)
    (form :
      let U := PowerSeries.mk fun n => initialX x y b g₂ n / n.factorial
      let V := PowerSeries.mk fun n => initialY x y b g₂ n / n.factorial
      let F := longX A T b₂
      let B := C (-2) * ySeries F
      (X^2*C x-F)^2*(X^2*(U+C x)+F) = (X^3*C y-B)^2*C (1/4) ∧
      (X^2*C x-F)*X*(V+C y)=(X^3*C y-B)*(C x-U)) :
    let F := longX A T b₂
    let xq := hValue F q / q^2
    let yq := (-2)*hValue (ySeries F) q / q^3
    let u := jetShift (initialX x y b g₂) q 0
    let v := jetShift (initialY x y b g₂) q 0
    (x-xq)^2*(u+x+xq)=(y-yq)^2/4 ∧ (x-xq)*(v+y)=(y-yq)*(x-u) := by
  obtain ⟨jet,ex,ey,eb⟩ := initial_spec x y b g₂
  rw [← ex] at hx
  rw [← ey] at hy
  rw [← eb] at hb
  obtain ⟨j₀,e₁,e₂,e₃⟩ := initial_spec (0:K) 0 0 0
  obtain ⟨_,⟨hf,_⟩,hB,_⟩ := translated_specializes p A T a₁ b₂ hA ha ht ha₁ ht₁ hb₂
    j₀ (by rw [e₁,norm_zero]; positivity) (by rw [e₂,norm_zero]; positivity)
    (by rw [e₃,norm_zero]; positivity) (by simp; positivity) hq hq hq hn
  have hp1 : 1 < (p:ℝ) := by exact_mod_cast hp.out.one_lt
  have hp0 := zero_lt_one.trans hp1
  have h4 : 1 ≤ (p:ℝ)^4 := one_le_pow₀ hp1.le
  have h24 : (p:ℝ)^3 ≤ (p:ℝ)^4 := pow_le_pow_right₀ hp1.le (by decide)
  have bd := jet.taylor_bound h4 (hx.trans h24)
    (hy.trans (pow_le_pow_left₀ (by positivity) h24 2)) (hb.trans h24)
    ((hg.trans (pow_le_pow_right₀ hp1.le (by decide : (3:ℕ) ≤ 4))).trans
      (le_self_pow₀ h4 (by decide : (3:ℕ) ≠ 0))) (inv_pos.mpr hp0) (hJet_factorial p K)
  simp only [div_inv_eq_mul,← pow_succ] at bd
  have spec (w : ℕ → K) (D : ℝ) (h : ∀ n : ℕ, ‖w n / n.factorial‖ ≤ D*((p:ℝ)^5)^n) :
      let P := PowerSeries.mk fun n => w n / n.factorial
      Specializes q ((p:ℝ)^5) P (hValue P q) := by
    apply Specializes.of_bound hf.1 hf.2.1 (A := D)
    intro n
    simpa only [coeff_mk] using h n
  have e := hValue_shift_form x y hn (spec _ _ fun n => (bd n).1)
    (spec _ _ fun n => (bd n).2.1) hf hB form
  simpa only [jetShift,Nat.zero_add,hValue,coeff_mk] using e
#print axioms chosenTowerShiftInitial
end Q484.HeightDisk

namespace Q484.Height
open PowerSeries Q484.HeightGrid Q484.HeightDisk
variable {K L I : Type} [NormedField K] [CharZero K] [NormedField L] [CharZero L]
  [CompleteSpace L] [IsUltrametricDist L]
set_option maxHeartbeats 2000000
theorem chosenTowerLocalChord (p : ℕ) [hp : Fact p.Prime] [NormedAlgebra ℚ_[p] L]
    (f : K →+* ℂ) (g : K →+* L) (g₂ g₃ : K) (Λ : PeriodPair)
    {S A ζ : ℂ → ℂ} (d : SlopeDisc S A Λ.weierstrassP Λ.derivWeierstrassP ζ ⊤)
    (simple : ∀ w, S w = 0 → deriv S w ≠ 0)
    (zero : ∀ w ∈ Λ.lattice, S w = 0)
    (dz : ∀ w, S w ≠ 0 → HasDerivAt ζ (-Λ.weierstrassP w) w)
    (hf₂ : f g₂ = Λ.g₂) (hf₃ : f g₃ = Λ.g₃)
    (E : WeierstrassCurve L) (W T : PowerSeries L)
    (h1 : ‖E.a₁‖ ≤ 1) (h2 : ‖E.a₂‖ ≤ 1) (h3 : ‖E.a₃‖ ≤ 1)
    (h4 : ‖E.a₄‖ ≤ 1) (h6 : ‖E.a₆‖ ≤ 1)
    (hw : LongWEquation E W)
    (hflow : derivative (X*T) = PowerSeries.subst (X*T) (longField E W))
    (x y b : K) (q : L)
    (hx : ‖g x‖ ≤ (p:ℝ)^3) (hy : ‖g y‖ ≤ ((p:ℝ)^3)^2)
    (hb : ‖g b‖ ≤ (p:ℝ)^3) (hg₂ : g g₂ = E.c₄/12) (hg₃ : g g₃ = E.c₆/216)
    (hq : ‖q‖ ≤ ((p:ℝ)^6)⁻¹) (hn : q ≠ 0)
    (z t : ℂ) (hs : S z ≠ 0)
    (fx : f x = Λ.weierstrassP z) (fy : f y = Λ.derivWeierstrassP z)
    (fb : f b = t - ζ z)
    (D : WeierstrassCurve.Affine ℂ) (u : ℂ →+ D.Point)
    (aff : ∀ w, S w ≠ 0 → ∃ he, u w = WeierstrassCurve.Affine.Point.some
      (Λ.weierstrassP w) (Λ.derivWeierstrassP w/2) he)
    (d1 : D.a₁ = 0) (d2 : D.a₂ = 0) (d3 : D.a₃ = 0)
    (a v : L) (hc : a = hValue (longX W⁻¹ T E.b₂) q / q^2)
    (htv : v = (-2)*hValue (ySeries (longX W⁻¹ T E.b₂)) q / q^3) :
    let F := longX W⁻¹ T E.b₂
    let xq := hValue F q / q^2
    let yq := (-2)*hValue (ySeries F) q / q^3
    let U := jetShift (initialX (g x) (g y) (g b) (g g₂)) q 0
    let V := jetShift (initialY (g x) (g y) (g b) (g g₂)) q 0
    (g y)^2 - 4*(g x)^3 + 2*(g g₂/2)*g x = v^2 - 4*a^3 + 2*(g g₂/2)*a ∧
    g x ≠ a ∧ (g x-a)^2*(U+g x+a)=(g y-v)^2/4 ∧ (g x-a)*(V+g y)=(g y-v)*(g x-U) := by
  rw [hc,htv]
  constructor
  · have eq : y^2 = 4*x^3 - g₂*x - g₃ := by
      apply f.injective
      rw [map_pow,map_sub,map_sub,map_mul,map_ofNat,map_pow,map_mul,fx,fy,hf₂,hf₃]
      exact Λ.derivWeierstrassP_sq z (fun h => hs (zero z h))
    have eqg := congrArg g eq
    simp only [map_pow,map_sub,map_mul,map_ofNat] at eqg
    obtain ⟨_,ax,ay,curve,_⟩ := longReceiveValue p E W T h1 h2 h3 h4 h6 hw hflow q hq hn
    rw [eqg,hg₂,hg₃]
    simp only [WeierstrassCurve.c₄,WeierstrassCurve.c₆,WeierstrassCurve.b₂,WeierstrassCurve.b₄,WeierstrassCurve.b₆] at curve ⊢
    linear_combination -4 * curve
  obtain ⟨F,hf,hg⟩ := normalizedX_period f g g₂ g₃ Λ d zero dz hf₂ hf₃ E W T hw hflow hg₂ hg₃
  have ser : ShortSeries (PowerSeries.map f F) (fun q => q^2 * Λ.weierstrassP q) := by
    rw [hf]
    exact shortLaurent_series d ((short_sigma_near d).mono dz)
  have form := initialShift_transfer f g x y b g₂ F
    (shortInitialShift Λ d simple zero dz t hs f F ser x y b g₂ hf₂ fx fy fb D u aff d1 d2 d3)
  rw [hg] at form
  obtain ⟨ha0,ha,ht,ha1,ht1,hb₂,hb₄⟩ := modelCoefficients p E W T h1 h2 h3 h4 h6 hw hflow
  have hg' : ‖g g₂ / 2‖ ≤ (p:ℝ)^3 := by
    have hp1 : 1 ≤ (p : ℝ) := by exact_mod_cast hp.out.one_le
    have hsq : ‖E.b₂ ^ 2‖ ≤ 1 := by rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) hb₂
    have h2' : ‖(2 : L)‖ ≤ 1 := by simpa using IsUltrametricDist.norm_natCast_le_one L 2
    rw [hg₂,show E.c₄/12 = E.b₂^2/12-2*E.b₄ by rw [WeierstrassCurve.c₄]; ring,
      div_eq_mul_inv _ (2 : L),norm_mul,pow_succ (p:ℝ) 2]
    refine mul_le_mul ?_ (disk_inv_two p) (norm_nonneg _) (by positivity)
    rw [sub_eq_add_neg]
    refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (norm_b₂_div_twelve p _ hsq) ?_)
    rw [norm_neg,norm_mul]
    exact ((mul_le_of_le_one_left (norm_nonneg _) h2').trans hb₄).trans (one_le_pow₀ hp1)
  refine ⟨?_,chosenTowerShiftInitial p W⁻¹ T E.a₁ E.b₂ ha0 ha ht ha1 ht1 hb₂
    (g x) (g y) (g b) (g g₂) q hx hy hb hg' hq hn form⟩
  obtain ⟨jet,ex,ey,eb⟩ := initial_spec (0:L) 0 0 0
  obtain ⟨_,⟨hspec,hunit⟩,_⟩ := translated_specializes p W⁻¹ T E.a₁ E.b₂ ha0 ha ht ha1 ht1 hb₂
    jet (by rw [ex,norm_zero]; positivity) (by rw [ey,norm_zero]; positivity)
    (by rw [eb,norm_zero]; positivity) (by simp; positivity) hq hq hq hn
  intro h
  rw [h] at hx
  rw [hspec.2.2.2,norm_mul,norm_pow] at hunit
  have hp1 : 1 < (p:ℝ) := by exact_mod_cast hp.out.one_lt
  have hp0 := zero_lt_one.trans hp1
  have hq1 : ‖q‖ ≤ 1 := hq.trans (inv_le_one_of_one_le₀ (one_le_pow₀ hp1.le))
  have hh := mul_le_mul (pow_le_of_le_one (norm_nonneg q) hq1 (by decide : (2:ℕ) ≠ 0)) hx
    (norm_nonneg _) (norm_nonneg q)
  rw [hunit] at hh
  have hlt : ‖q‖ * (p:ℝ)^3 < 1 := calc
    _ ≤ ((p:ℝ)^6)⁻¹ * (p:ℝ)^3 := mul_le_mul_of_nonneg_right hq (by positivity)
    _ < 1 := (inv_mul_lt_iff₀ (by positivity : 0 < (p:ℝ)^6)).mpr (by
      rw [mul_one]; exact pow_lt_pow_right₀ hp1 (by decide))
  exact (not_lt_of_ge hh) hlt
#print axioms chosenTowerLocalChord
end Q484.Height
