import Q484.Unnumbered20.WidePath
import Q484.Spectral.PatternEntropyThree

namespace Q484.Unnumbered20
open Q484.Spectral
set_option maxHeartbeats 2600000
set_option maxRecDepth 8192

private theorem savingRootBound (x : ℝ) (hx : 0 ≤ x) (hx' : x ≤ 1/2) :
    let g := (Real.sqrt (1+4*x)-1)/2
    0 ≤ g ∧ g ≤ x ∧ g ≤ 1/2 := by
  intro g
  have hs : 1 ≤ Real.sqrt (1+4*x) := by
    simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt (show (1:ℝ) ≤ 1+4*x by linarith)
  have hg : 0 ≤ g := by unfold g; linarith
  have he : g^2 + g = x := by
    unfold g
    nlinarith only [Real.sq_sqrt (show 0 ≤ 1+4*x by positivity)]
  have hle : g ≤ x := by linarith only [he,sq_nonneg g]
  exact ⟨hg,hle,hle.trans hx'⟩

private theorem stationLossGap (C γ dim tree allowance : ℝ)
    (hc0 : 309 ≤ C) (hg : γ ≤ 1/2) (hd : dim ≤ 10)
    (ht : tree ≤ (1+2*γ)*2) (cost : ℝ) (gap : cost + 3*C < allowance) :
    cost + dim + tree < allowance := by
  linarith only [hc0,hg,hd,ht,gap]

private theorem stationDimension (ρ x : ℝ) (h : ρ*x ≤ 1) :
    ρ*(10*x) ≤ 10 := by
  rw [mul_left_comm]
  exact (mul_le_mul_of_nonneg_left h (by norm_num : (0:ℝ) ≤ 10)).trans_eq (mul_one _)

theorem u29_station_saving_budget (U ρ : ℝ) (cardF cardL : ℕ)
    (hu : 40 ≤ U) (hc : (cardF:ℝ)+cardL+cardF ≤ U)
    (hr : 0 ≤ ρ) (hr' : ρ ≤ 2/3) (hsmall : ρ*U^101 ≤ 1) :
    let t := U^100
    let γ := (Real.sqrt (1+4*((U^20)⁻¹)^2)-1)/2
    let C := 3*((103:ℝ)+cardF+cardL+cardF)
    U^60/2 ≤ t*γ ∧ t*γ ≤ U^60 ∧ 0 ≤ γ ∧ γ ≤ 1/2 ∧
    C*U + ρ*(10*U^101) + (1+2*γ)*patternEntropy ρ < t*γ/2 := by
  intro t γ C
  have hp : 0 < U := by linarith
  have h1 : 1 ≤ U := by linarith
  have h2 : 2 ≤ U := by linarith
  have hx : ((U^20)⁻¹)^2 ≤ 1/2 := by
    rw [inv_pow,← pow_mul,one_div]
    simpa only [one_div] using one_div_le_one_div_of_le (by norm_num : (0:ℝ) < 2)
      (h2.trans ((pow_one U).symm.le.trans (pow_le_pow_right₀ h1 (by decide : 1 ≤ 20*2))))
  obtain ⟨hg,hle,hg'⟩ := savingRootBound _ (sq_nonneg ((U^20)⁻¹)) hx
  change 0 ≤ γ at hg
  change γ ≤ ((U^20)⁻¹)^2 at hle
  change γ ≤ 1/2 at hg'
  have lower := pathSaving U t γ h1 le_rfl rfl
  have upper : t*γ ≤ U^60 := by
    apply (mul_le_mul_of_nonneg_left hle (show 0 ≤ t by unfold t; positivity)).trans_eq
    unfold t
    rw [inv_pow,← pow_mul,show (100:ℕ) = 60+20*2 by decide,pow_add,
      mul_assoc,mul_inv_cancel₀ (by positivity),mul_one]
  refine ⟨by linarith only [lower],upper,hg,hg',?_⟩
  have hC : C ≤ U^3 := by
    have hs : 40*U ≤ U^2 := by nlinarith only [mul_le_mul_of_nonneg_right hu hp.le]
    have ht : U^2 ≤ U^3 := pow_le_pow_right₀ h1 (by decide)
    unfold C
    linarith only [hc,hu,hs,ht]
  have hc0 : 309 ≤ C := by
    unfold C
    linarith only [Nat.cast_nonneg (α := ℝ) cardF,Nat.cast_nonneg (α := ℝ) cardL]
  have ent : patternEntropy ρ ≤ 2 := by
    apply (patternEntropy_le_log_three ρ ⟨hr,by linarith⟩).trans
    apply (div_le_iff₀ (Real.log_pos (by norm_num : (1:ℝ) < 2))).mpr
    have h := Real.log_le_log (by norm_num : (0:ℝ) < 3)
      (by norm_num : (3:ℝ) ≤ (2:ℝ)^2)
    rw [Real.log_pow] at h
    simpa using h
  have tree := mul_le_mul_of_nonneg_left ent (show 0 ≤ 1+2*γ by linarith)
  have gap : C*U + 3*C < t*γ/2 :=
    wide_path_gap (U := U) (K := C) (t := t) (γ := γ) h2 hC le_rfl rfl
  exact stationLossGap C γ (ρ*(10*U^101)) ((1+2*γ)*patternEntropy ρ) (t*γ/2)
    hc0 hg' (stationDimension ρ (U^101) hsmall) tree (C*U) gap

#print axioms u29_station_saving_budget
end Q484.Unnumbered20
