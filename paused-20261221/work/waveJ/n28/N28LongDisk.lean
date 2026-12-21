import Mathlib

namespace Q484.N28

open Filter Topology

variable {K : Type*} [NormedField K]

def longCoeff (u r s t z : K) : Fin 5 → K :=
  ![2*s/u, (3*r-(1+z)-s^2)/u^2, 2*t/u^3,
    (3*r^2-2*(1+z)*r+z-2*s*t)/u^4, (r*(r-1)*(r-z)-t^2)/u^6]

def longDisc (u z : K) : K := 16*z^2*(z-1)^2/u^12

theorem longChange (u r s t z x y : K) (hu : u ≠ 0) :
    (u^3*y+u^2*s*x+t)^2 - (u^2*x+r)*(u^2*x+r-1)*(u^2*x+r-z) =
      u^6 * (y^2 + longCoeff u r s t z 0*x*y + longCoeff u r s t z 2*y -
        (x^3 + longCoeff u r s t z 1*x^2 + longCoeff u r s t z 3*x +
          longCoeff u r s t z 4)) := by
  simp [longCoeff]
  field_simp
  <;> ring

theorem longDisk (ultra : ∀ x y : K, ‖x + y‖ ≤ max ‖x‖ ‖y‖)
    (a u r s t : K) (hint : ∀ i, ‖longCoeff u r s t a i‖ ≤ 1)
    (hunit : ‖longDisc u a‖ = 1) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∀ z : K, ‖z - a‖ < ρ →
      (∀ i : Fin 5, ‖longCoeff u r s t z i‖ ≤ 1 ∧
        ‖longCoeff u r s t z i - longCoeff u r s t a i‖ < 1) ∧
      ‖longDisc u z‖ = 1 := by
  have small (f : K → K) (hf : Continuous f) :
      ∀ᶠ z in 𝓝 a, ‖f z - f a‖ < 1 := by
    have hc : Continuous (fun z => ‖f z - f a‖) :=
      (hf.sub continuous_const).norm
    exact hc.continuousAt.eventually (gt_mem_nhds (by simp))
  have hc : ∀ᶠ z in 𝓝 a, ∀ i : Fin 5,
      ‖longCoeff u r s t z i - longCoeff u r s t a i‖ < 1 := by
    apply Filter.eventually_all.mpr
    intro i
    apply small (fun z => longCoeff u r s t z i)
    fin_cases i <;> simp [longCoeff] <;> fun_prop
  have hd := small (longDisc u) (by unfold longDisc; fun_prop)
  obtain ⟨ρ, hρ, hball⟩ := Metric.mem_nhds_iff.mp (hc.and hd)
  refine ⟨ρ, hρ, fun z hz => ?_⟩
  obtain ⟨hz₁, hz₂⟩ := hball (show z ∈ Metric.ball a ρ by
    rw [Metric.mem_ball, dist_eq_norm]; exact hz)
  have bound (x y : K) : ‖x‖ ≤ max ‖x-y‖ ‖y‖ := by
    simpa only [sub_add_cancel] using ultra (x-y) y
  refine ⟨fun i => ⟨(bound _ _).trans (max_le (hz₁ i).le (hint i)), hz₁ i⟩, ?_⟩
  refine le_antisymm ((bound _ _).trans (max_le hz₂.le hunit.le)) ?_
  have h := bound (longDisc u a) (longDisc u z)
  rw [hunit, norm_sub_rev] at h
  exact (le_max_iff.mp h).resolve_left (not_le.mpr hz₂)

end Q484.N28
