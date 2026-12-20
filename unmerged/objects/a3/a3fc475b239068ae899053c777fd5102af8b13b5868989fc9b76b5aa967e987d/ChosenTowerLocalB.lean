import Q484.HeightFull.ShiftBPeriod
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
set_option maxHeartbeats 1800000
theorem chosenTowerLocalB (p : ℕ) [hp : Fact p.Prime] [NormedAlgebra ℚ_[p] L]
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
    (a v χ : L)
    (hc : a = hValue (longX W⁻¹ T E.b₂) q / q^2)
    (ht' : v = (-2)*hValue (ySeries (longX W⁻¹ T E.b₂)) q / q^3)
    (hz : χ = q⁻¹ + hValue (derivative (sigmaLog (longX W⁻¹ T E.b₂))) q)
    (hne : g x ≠ a) :
    jetShiftB (initialB (g x) (g y) (g b) (g g₂)) q 0 0 =
      g b - χ - (g y-v)/(2*(g x-a)) := by
  obtain ⟨F,hf,hg⟩ := normalizedX_period f g g₂ g₃ Λ d zero dz hf₂ hf₃ E W T hw hflow hg₂ hg₃
  have ser : ShortSeries (PowerSeries.map f F) (fun q => q^2 * Λ.weierstrassP q) := by
    rw [hf]
    exact shortLaurent_series d ((short_sigma_near d).mono dz)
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
  obtain ⟨jet,ex,ey,eb⟩ := initial_spec (g x) (g y) (g b) (g g₂)
  obtain ⟨j0,e0,e1,e2⟩ := initial_spec (0:L) 0 0 0
  obtain ⟨_,⟨hspec,_⟩,hys,_⟩ := translated_specializes p W⁻¹ T E.a₁ E.b₂ ha0 ha ht ha1 ht1 hb₂
    j0 (by rw [e0,norm_zero]; positivity) (by rw [e1,norm_zero]; positivity)
    (by rw [e2,norm_zero]; positivity) (by simp; positivity) hq hq hq hn
  rw [hc] at hne
  obtain ⟨j,ax,ay,ab⟩ := initial_spec x y b g₂
  have eq : g ∘ initialB x y b g₂ = initialB (g x) (g y) (g b) (g g₂) :=
    funext fun n => ((j.transport g).uniq jet ((congrArg g ax).trans ex.symm)
      ((congrArg g ay).trans ey.symm) ((congrArg g ab).trans eb.symm) n).2.2
  have hp1 : 1 ≤ (p:ℝ) := by exact_mod_cast hp.out.one_le
  have hp3 : 1 ≤ (p:ℝ)^3 := one_le_pow₀ hp1
  have h23 : (p:ℝ)^2 ≤ (p:ℝ)^3 := pow_le_pow_right₀ hp1 (by decide)
  have spec := shift_b_period Λ d simple zero dz t hs f g F ser j hf₂
    ((congrArg f ax).trans fx) ((congrArg f ay).trans fy) ((congrArg f ab).trans fb)
    p 0 q (hValue (longX W⁻¹ T E.b₂) q / q^2) ((-2)*hValue (ySeries (longX W⁻¹ T E.b₂)) q / q^3) hn (by rw [ax]; exact hne)
    (by rw [ax]; exact hx)
    (by rw [ay]; exact hy)
    (by rw [ab]; exact hb) (hg'.trans (le_self_pow₀ hp3 (by decide))) hq
    (by rw [hg]; exact (longUnits p W⁻¹ T E.a₁ E.b₂ ha0 ha ht ha1 ht1 hb₂).1.2)
    (by rw [hg]; exact hspec) (by rw [hg]; exact hys)
  rw [eq,ab,ay,ax,hg] at spec
  rw [hc,ht',hz,spec]
  ring
#print axioms chosenTowerLocalB
end Q484.Height
