import JActualAppProbeFour
import Q484.Spectral.StepLength
import Q484.Spectral.StationAbscissa
namespace Q484.Spectral
open Q484.Tensor Q484.Unnumbered20 Q484.Perimeter Real
open scoped Classical
set_option maxHeartbeats 2300000

theorem actualProbeGeometry29 {s : ℕ} {U : ℝ}
    (hs : 0 < s) (hu : 40 ≤ U) (hsu : (s : ℝ) ≤ U) (j : Fin s)
    {f : ProbeImage} (hf : targetImages completeOrdinaryTargetsN6 f)
    {Q : OrdinarySystem (Bool × Bool)} {a : ℝ}
    (hn : ProbeNormal f.cost (fun i => extendedPosition s U (stepSite j i)) Q a) :
    let x := stationAbscissa s U
    let u := stationProjection x s j.rev.val
    let ℓ := stationLength x (U^20)⁻¹ s j.rev.val
    (U^4)⁻¹ ≤ ℓ ∧ 0 ≤ u ∧ u ≤ ℓ ∧ ℓ - u ≤ 2*(U^20)⁻¹ ∧ a ≤ 2*ℓ := by
  intro x u ℓ
  have hu8 : 8 ≤ U := by linarith
  have hp : 0 < U := by linarith
  obtain ⟨h0, _, hx, hstep, hm⟩ := stationAbscissa_bounds hs hu8 hsu
  have hnonneg (k : ℕ) (hk : k < s) : 0 ≤ x k := by
    cases k with
    | zero => exact h0.ge
    | succ k => exact (hx k (by omega)).1
  have h1 : x (j.rev.val + 1) ≤ 1/2 := (hx _ j.rev.isLt).2.2
  have hi := hnonneg _ j.rev.isLt
  have h := stationLengthBounds (x := x) j.rev.isLt (hm _ j.rev.isLt)
    (by linarith only [hi,h1]) (by positivity : 0 ≤ (U^20)⁻¹)
  have hmin : (U^4)⁻¹ ≤ u := by
    simpa only [u,x,stationProjection,ite_eq_right j.rev.isLt.ne] using hstep _ j.rev.isLt
  refine ⟨hmin.trans h.1, (by positivity : 0 ≤ (U^4)⁻¹).trans hmin, h.1, h.2, ?_⟩
  have ht := ProbeFour29.actualProbeFour29 hf hn (false,false) (false,true)
    (true,false) (true,true) (by decide) (by decide) (by decide)
    (by rintro ⟨b,c⟩; cases b <;> cases c <;> simp)
  obtain ⟨_,incl,left,right⟩ := stepLength j hu8 hsu
  have small : 2*(U^20)⁻¹ ≤ (U^4)⁻¹ := by
    rw [← div_eq_mul_inv, ← one_div, div_le_div_iff₀ (by positivity) (by positivity), one_mul]
    have hpow := pow_le_pow_right₀ (by linarith : 1 ≤ U) (by decide : 5 ≤ 20)
    calc
      2 * U^4 ≤ U * U^4 := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ = U^5 := by ring
      _ ≤ U^20 := hpow
  have hb : a ≤ (U^20)⁻¹ + ℓ + (U^20)⁻¹ :=
    ht.trans (add_le_add (add_le_add left incl.le) right)
  linarith only [hb, small, show (U^4)⁻¹ ≤ ℓ from hmin.trans h.1]
#print axioms actualProbeGeometry29
end Q484.Spectral


