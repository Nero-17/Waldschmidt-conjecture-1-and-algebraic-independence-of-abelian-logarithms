import Q484.Readout.StationSeries
import Q484.Arch.Series

namespace Q484.CrystalFull
open Q484.Smooth Q484.Readout Q484.Arch

theorem joint_shift_circle {K G : Type} [Field K] {d J : ℕ}
    (τ : K →+* ℂ) (a : G → (Fin d → ℕ) → K) (ψ : G → ℂ) (w : Fin d → ℂ)
    (x : G) (f : (Fin d → ℂ) → ℂ) {r ε : ℝ}
    (hr : 0 < r) (hr' : r ≤ 1) (he : 0 ≤ ε)
    (hs : ∀ z : Fin d → ℂ, (∀ j, ‖z j‖ = 1) →
      HasSum (fun i => τ (a x i) * (r : ℂ) ^ (∑ j, i j) * ∏ j, z j ^ i j) (f z))
    (hf : ∀ z : Fin d → ℂ, (∀ j, ‖z j‖ = 1) →
      ‖f z - ψ x * Complex.exp (∑ j, w j * ((r : ℂ) * z j))‖ ≤ ε * r ^ J) :
    ∀ i : Fin d → ℕ, (∑ j, i j) < J →
      ‖τ (a x i) - stationJetCoeff ψ (fun _ => w) x i‖ ≤ ε := by
  intro i hi
  have hs' (z : Fin d → ℂ) (hz : ∀ j, ‖z j‖ = 1) :
      HasSum (fun l => (τ (a x l) - stationJetCoeff ψ (fun _ => w) x l) *
        (r : ℂ) ^ (∑ j, l j) * ∏ j, z j ^ l j)
        (f z - ψ x * Complex.exp (∑ j, w j * ((r : ℂ) * z j))) := by
    simpa only [sub_mul] using (hs z hz).sub (stationSeries ψ (fun _ => w) x r z)
  have h := polycircle_series_coeff_le
    (fun l => (τ (a x l) - stationJetCoeff ψ (fun _ => w) x l) *
      (r : ℂ) ^ (∑ j, l j)) i
    (fun z => f z - ψ x * Complex.exp (∑ j, w j * ((r : ℂ) * z j)))
    (by simpa using (hs' (fun _ => 1) (by simp)).summable.norm) hs' hf
  rw [norm_mul,norm_pow,Complex.norm_real,Real.norm_of_nonneg hr.le] at h
  exact le_of_mul_le_mul_right
    (h.trans (mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hr.le hr' hi.le) he))
    (pow_pos hr _)

end Q484.CrystalFull
