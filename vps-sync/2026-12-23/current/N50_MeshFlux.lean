import N50_Mesh
import N50_Flux
import N50MeshFluxUpper

namespace Q484.Spectral
open Q484.Tensor MeasureTheory Filter Real
open scoped Classical
noncomputable section
attribute [local instance] FixedPorts.positive
set_option maxHeartbeats 2200000

/-- One direction selector and one coefficient for every mesh size.
The normalization is the count of cells divided by R, with the same
base-two weights and antipodal measure on both sides. -/
theorem n50_mesh_flux {r : ℕ} {J : Type} [Fintype J]
    (P : ∀ R, J → FixedPorts r R)
    (hs : ∀ R j, (P R j).sites = (P 0 j).sites)
    (hm : ∀ R j, (P R j).m = (P 0 j).m)
    (x : Fin r → ℝ × ℝ) (origin : ℝ × ℝ)
    (star : J → Bool × ℝ → Fin r)
    (hmeas : ∀ j, Measurable (star j))
    (hi : ∀ j d, star j d ∈ (P 0 j).sites)
    (hmax : ∀ j d, ∀ k ∈ (P 0 j).sites, direction d (x k) ≤ direction d (x (star j d))) :
    let w := ∑ j, Real.logb 2 (P 0 j).m * Q484.Tensor.δ ((P 0 j).sites.image x)
    ∃ C : ℝ, 0 ≤ C ∧ ∀ ε : ℝ, 0 < ε → ∀ᶠ R : ℕ in atTop,
      let N := ((Fintype.card (LatticeCell r R) / R : ℕ) : ℝ)
      (∫ d, n50OriginalFlux (P R) x origin star d ∂directionMeasure) = N * w ∧
      |meshFlux P x origin direction star directionMeasure ε R - N * w| ≤ C * ε * N := by
  intro w
  have hn (j : J) : (P 0 j).sites.Nonempty := ⟨_,hi j (true,0)⟩
  have hw : w = ∑ j, (log ((P 0 j).m : ℝ) / log 2) *
      ∫ d, (P 0 j).sites.sup' (hn j) (fun k => direction d (x k)) ∂directionMeasure := by
    unfold w
    refine Finset.sum_congr rfl fun j _ => ?_
    exact congrArg (fun z => log ((P 0 j).m : ℝ) / log 2 * z)
      (directionFluxIntegral x _ (hn j)).symm
  let C := meshFluxCoefficient P directionMeasure
  refine ⟨max C 0, le_max_right _ _, ?_⟩
  intro ε hε
  have he := meshFluxError P x origin direction star hn _
    directionFlip_preserving direction_flip
    (fun v => directionIntegrable _ (fun b => (direction_continuous b v).continuousOn))
    (fun j => directionFluxIntegrable x _ (hn j)) hi hmax hmeas direction_sub_le w hw ε hε
  filter_upwards [he, eventually_gt_atTop (0 : ℕ)] with R hR hr
  let N := ((Fintype.card (LatticeCell r R) / R : ℕ) : ℝ)
  constructor
  · have hmem : ∀ j d, star j d ∈ (P R j).sites := by
      intro j d
      rw [hs]
      exact hi j d
    have hbig : ∀ j d, ∀ k ∈ (P R j).sites, direction d (x k) ≤ direction d (x (star j d)) := by
      intro j d
      rw [hs]
      exact hmax j d
    rw [n50_flux (P R) x origin hr star hmem hbig]
    simp only [w,hs R,hm R]
  · change |meshFlux P x origin direction star directionMeasure ε R - N * w| ≤ max C 0 * ε * N
    have hnR : N = (R : ℝ)^(r+2) := by
      unfold N
      rw [(n50_counts r R hr).2,Nat.cast_pow]
    rw [hnR,mul_comm (max C 0 * ε)]
    exact hR.trans (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right (le_max_left C 0) hε.le) (by positivity))

#print axioms n50_mesh_flux
end
end Q484.Spectral
