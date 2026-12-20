import Q484.JointCrystal.PairDiscTaylorN7
namespace Q484.Arch
open Filter Topology
noncomputable section

def pairDiscHomogeneousN7 {d : ℕ} (c : (Fin d → ℕ) → ℂ) (v : Fin d → ℂ) (n : ℕ) : ℂ :=
  ∑' a : {a : Fin d → ℕ // (∑ i, a i) = n}, c a.val * ∏ i, v i ^ a.val i

theorem pairDiscGroupN7 {d : ℕ} (c : (Fin d → ℕ) → ℂ) (v : Fin d → ℂ) (z y : ℂ)
    (h : HasSum (fun a : Fin d → ℕ => c a * z ^ (∑ i, a i) * ∏ i, v i ^ a i) y) :
    HasSum (fun n => pairDiscHomogeneousN7 c v n * z ^ n) y := by
  classical
  let deg := fun a : Fin d → ℕ => ∑ i, a i
  let f := fun a : Fin d → ℕ => c a * z ^ (∑ i, a i) * ∏ i, v i ^ a i
  let e := Equiv.sigmaFiberEquiv deg
  have hf : Summable f := h.summable
  have hg : Summable (fun p => f (e p)) := e.summable_iff.mpr hf
  have H := hg.sigma.hasSum
  have ht : (∑' p, f (e p)) = y := (e.tsum_eq f).trans h.tsum_eq
  rw [← hg.tsum_sigma, ht] at H
  refine H.congr_fun ?_
  intro n
  unfold pairDiscHomogeneousN7
  rw [← tsum_mul_right]
  apply tsum_congr
  intro a
  change (c a.val * ∏ i, v i ^ a.val i) * z ^ n =
    c a.val * z ^ (∑ i, a.val i) * ∏ i, v i ^ a.val i
  rw [a.property]
  ring

theorem pairDiscExtractN7 {d : ℕ} (c : (Fin d → ℕ) → ℂ) (k : Fin d → ℕ)
    {B : ℝ} (h : ∀ v : Fin d → ℂ, (∀ j, ‖v j‖ = 1) →
      ‖pairDiscHomogeneousN7 c v (∑ i, k i)‖ ≤ B) : ‖c k‖ ≤ B := by
  classical
  let n := ∑ i, k i
  let S : Set (Fin d → ℕ) := {a | (∑ i, a i) = n}
  have hs : S.Finite := by
    apply (Set.finite_Iic (fun _ : Fin d => n)).subset
    intro a ha i
    exact (Finset.single_le_sum (f := a) (fun _ _ => Nat.zero_le _)
      (Finset.mem_univ i)).trans (le_of_eq ha)
  refine polycircle_sum_coeff_le hs.toFinset c k (hs.mem_toFinset.mpr rfl) ?_
  intro v hv
  have he : pairDiscHomogeneousN7 c v n =
      ∑ j ∈ hs.toFinset, c j * ∏ i, v i ^ j i := by
    let f := fun j : Fin d → ℕ => c j * ∏ i, v i ^ j i
    change (∑' j : S, f j.val) = ∑ j ∈ hs.toFinset, f j
    rw [tsum_subtype S f]
    rw [tsum_eq_sum (s := hs.toFinset) (fun j hj =>
      Set.indicator_of_notMem (fun h => hj (hs.mem_toFinset.mpr h)) f)]
    exact Finset.sum_congr rfl (fun j hj => Set.indicator_of_mem (hs.mem_toFinset.mp hj) f)
  rw [← he]
  exact h v hv

theorem pairDiscEstimateN7 {d : ℕ} (c : (Fin d → ℕ) → ℂ)
    (F : (Fin d → ℂ) → ℂ) {r R B : ℝ} (hr : 0 < r) (hrR : r < R)
    (hs : ∀ v : Fin d → ℂ, (∀ j, ‖v j‖ = 1) → ∀ᶠ t in 𝓝 (0 : ℂ),
      HasSum (fun a => c a * t^(∑ i, a i) * ∏ i, v i ^ a i) (F (t • v)))
    (hd : ∀ v : Fin d → ℂ, (∀ j, ‖v j‖ = 1) →
      DifferentiableOn ℂ (fun t : ℂ => F (t • v)) (Metric.ball 0 R))
    (hb : ∀ w, ‖w‖ ≤ r → ‖F w‖ ≤ B) (k : Fin d → ℕ) :
    ‖c k‖ ≤ B / r^(∑ i, k i) := by
  apply pairDiscExtractN7
  intro v hv
  refine pairDiscTaylorN7 (fun t : ℂ => F (t • v)) (pairDiscHomogeneousN7 c v)
    hr hrR ?_ (hd v hv) ?_ _
  · filter_upwards [hs v hv] with t ht
    exact pairDiscGroupN7 c v t _ ht
  · intro t ht
    apply hb
    rw [norm_smul]
    exact (mul_le_of_le_one_right (norm_nonneg t)
      ((pi_norm_le_iff_of_nonneg zero_le_one).mpr (fun i => (hv i).le))).trans ht

end
#print axioms pairDiscEstimateN7
end Q484.Arch
