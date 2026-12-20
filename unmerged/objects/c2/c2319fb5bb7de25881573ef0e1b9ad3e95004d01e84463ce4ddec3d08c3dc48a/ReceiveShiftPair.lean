import Q484.HeightFull.InitialShiftTransfer
import Q484.HeightFull.ShortInitialShift
import Q484.HeightFull.HValuePeriod
import Q484.HeightFull.HValueShiftInitial
import Q484.HeightFull.LongShiftAdd
import Q484.HeightFull.LongReceiveValue
namespace Q484.Height
open PowerSeries Q484.HeightGrid Q484.HeightDisk
variable {K L I : Type} [NormedField K] [CharZero K] [NormedField L] [CharZero L]
  [CompleteSpace L] [IsUltrametricDist L]
set_option maxHeartbeats 2000000
theorem receive_shift_pair (p : ℕ) [hp : Fact p.Prime] [NormedAlgebra ℚ_[p] L]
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
    (hx : ‖g x‖ ≤ (p:ℝ)^2) (hy : ‖g y‖ ≤ (p:ℝ)^2)
    (hb : ‖g b‖ ≤ (p:ℝ)^2) (hg₂ : g g₂ = E.c₄/12) (hg₃ : g g₃ = E.c₆/216)
    (hq : ‖q‖ ≤ ((p:ℝ)^6)⁻¹) (hn : q ≠ 0)
    (z t : ℂ) (hs : S z ≠ 0)
    (fx : f x = Λ.weierstrassP z) (fy : f y = Λ.derivWeierstrassP z)
    (fb : f b = t - ζ z)
    (D : WeierstrassCurve.Affine ℂ) (u : ℂ →+ D.Point)
    (aff : ∀ w, S w ≠ 0 → ∃ he, u w = WeierstrassCurve.Affine.Point.some
      (Λ.weierstrassP w) (Λ.derivWeierstrassP w/2) he)
    (d1 : D.a₁ = 0) (d2 : D.a₂ = 0) (d3 : D.a₃ = 0) :
    let F := longX W⁻¹ T E.b₂
    let xq := hValue F q / q^2
    let yq := (-2)*hValue (ySeries F) q / q^3
    let U := jetShift (initialX (g x) (g y) (g b) (g g₂)) q 0
    let V := jetShift (initialY (g x) (g y) (g b) (g g₂)) q 0
    g x ≠ xq ∧ (g x-xq)^2*(U+g x+xq)=(g y-yq)^2/4 ∧ (g x-xq)*(V+g y)=(g y-yq)*(g x-U) := by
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
  refine ⟨?_,hValue_shift_initial p W⁻¹ T E.a₁ E.b₂ ha0 ha ht ha1 ht1 hb₂
    (g x) (g y) (g b) (g g₂) q hx hy hb hg' hq hn form⟩
  obtain ⟨jet,ex,ey,eb⟩ := initial_spec (g x) (g y) (g b) (g g₂)
  obtain ⟨_,⟨hspec,hunit⟩,_⟩ := translated_specializes p W⁻¹ T E.a₁ E.b₂ ha0 ha ht ha1 ht1 hb₂
    jet (by rw [ex]; exact hx) (by rw [ey]; exact hy) (by rw [eb]; exact hb) hg' hq hq hq hn
  exact hValue_x_ne (by exact_mod_cast hp.out.one_lt) hn hq hspec hunit hx
#print axioms receive_shift_pair
end Q484.Height
