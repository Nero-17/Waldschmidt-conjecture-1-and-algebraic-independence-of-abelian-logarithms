import Q484.MixedSlots.ThreeGridPoleN6
import Q484.MixedSlots.ThreeShiftComplexHitN7
namespace Q484.MixedSlots
open Q484.ChartPhysical Q484.Crystal Filter
open scoped PeriodPair Topology
set_option maxHeartbeats 1300000
private theorem chart_power_polesN7 (n : ℕ) (K D : Set ℂ) (hK : IsCompact K) (f : ℂ → ℂ)
    (reg : ∀ p ∈ K, p ∉ D → ContinuousAt f p)
    (pole : ∀ p ∈ K, p ∈ D → ∃ g : ℂ → ℂ, ContinuousAt g p ∧
      ∀ᶠ z in 𝓝 p, z ≠ p → (z-p)^n*f z = g z) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ z ∈ K, ∀ ε : ℝ, 0 < ε → ε ≤ 1 →
      (∀ p ∈ D, ε ≤ ‖z-p‖) → ‖f z‖ ≤ C / ε^n := by
  classical
  have localBound : ∀ p ∈ K, ∃ c : ℝ, 0 ≤ c ∧ ∀ᶠ z in 𝓝 p,
      ∀ ε : ℝ, 0 < ε → ε ≤ 1 → (∀ a ∈ D, ε ≤ ‖z-a‖) → ‖f z‖ * ε^n ≤ c := by
    intro p hp
    by_cases hd : p ∈ D
    · obtain ⟨g,hg,he⟩ := pole p hp hd
      refine ⟨‖g p‖ + 1, by positivity, ?_⟩
      filter_upwards [he, hg.norm.eventually (gt_mem_nhds (lt_add_one ‖g p‖))] with z hz hb
      intro ε hε _ ha
      have hn : z ≠ p := sub_ne_zero.mp (norm_pos_iff.mp (hε.trans_le (ha p hd)))
      calc
        _ ≤ ‖f z‖ * ‖z-p‖^n := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hε.le (ha p hd) n) (norm_nonneg _)
        _ = ‖g z‖ := by rw [← hz hn, norm_mul, norm_pow, mul_comm]
        _ ≤ _ := le_of_lt hb
    · refine ⟨‖f p‖ + 1, by positivity, ?_⟩
      filter_upwards [(reg p hp hd).norm.eventually (gt_mem_nhds (lt_add_one ‖f p‖))] with z hz
      intro ε hpos hε _
      exact (mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (by positivity) hε)).trans (le_of_lt hz)
  choose c hc hl using localBound
  let U (p : ℂ) (hp : p ∈ K) := {z : ℂ | ∀ ε : ℝ, 0 < ε → ε ≤ 1 →
    (∀ a ∈ D, ε ≤ ‖z-a‖) → ‖f z‖ * ε^n ≤ c p hp}
  obtain ⟨s, hs⟩ := hK.elim_finite_subcover
    (fun p : K => interior (U p.val p.property)) (fun _ => isOpen_interior)
    (fun z hz => Set.mem_iUnion.mpr ⟨⟨z,hz⟩, mem_interior_iff_mem_nhds.mpr (hl z hz)⟩)
  refine ⟨∑ p ∈ s, c p.val p.property, Finset.sum_nonneg (fun p _ => hc _ _), ?_⟩
  intro z hz ε hε he ha
  obtain ⟨p,hp,hz'⟩ := Set.mem_iUnion₂.mp (hs hz)
  have hmem : z ∈ U p.val p.property := interior_subset hz'
  exact (le_div_iff₀ (pow_pos hε n)).mpr ((hmem ε hε he ha).trans
    (Finset.single_le_sum (f := fun p : K => c p.val p.property) (fun p _ => hc _ _) hp))

theorem threeShiftComplexOutsideN7 (L : PeriodPair) (K : Set ℂ) (hK : IsCompact K) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ z ∈ K, ∀ ε : ℝ, 0 < ε → ε ≤ 1 →
      (∀ p ∈ L.lattice, ε ≤ ‖z-p‖) →
      ‖tracePeriodZeta L z‖ ≤ C / ε ∧ ‖℘[L] z‖ ≤ C / ε^2 ∧ ‖℘'[L] z‖ ≤ C / ε^3 := by
  obtain ⟨a,ha,za⟩ := chart_power_polesN7 1 K (L.lattice : Set ℂ) hK (tracePeriodZeta L)
    (fun p _ hp => (trace_period_zeta_deriv L p hp).continuousAt) (by
      intro p _ hp
      obtain ⟨f,hf,h⟩ := threeGridPoleN6 L ⟨p,hp⟩
      refine ⟨fun z => 1 + (z-p)*f z,continuousAt_const.add
        ((continuousAt_id.sub continuousAt_const).mul hf.continuousAt),?_⟩
      filter_upwards [h] with z hz
      intro hn
      rw [(hz hn).1,pow_one,mul_add,mul_inv_cancel₀ (sub_ne_zero.mpr hn)])
  obtain ⟨b,hb,xb⟩ := chart_power_polesN7 2 K (L.lattice : Set ℂ) hK ℘[L]
    (fun p _ hp => (trace_period_dx L p hp).continuousAt) (by
      intro p _ hp
      obtain ⟨f,hf,h⟩ := threeGridPoleN6 L ⟨p,hp⟩
      refine ⟨fun z => 1 - (z-p)^2*deriv f z,continuousAt_const.sub
        (((continuousAt_id.sub continuousAt_const).pow 2).mul hf.deriv.continuousAt),?_⟩
      filter_upwards [h] with z hz
      intro hn
      rw [(hz hn).2.1,mul_sub,mul_comm ((z-p)^2),div_mul_cancel₀ _ (pow_ne_zero 2 (sub_ne_zero.mpr hn))])
  obtain ⟨c,hc,yc⟩ := chart_power_polesN7 3 K (L.lattice : Set ℂ) hK ℘'[L]
    (fun p _ hp => (trace_period_dy L p hp).continuousAt) (by
      intro p _ hp
      obtain ⟨f,hf,h⟩ := threeGridPoleN6 L ⟨p,hp⟩
      refine ⟨fun z => -2 - (z-p)^3*deriv (deriv f) z,continuousAt_const.sub
        (((continuousAt_id.sub continuousAt_const).pow 3).mul hf.deriv.deriv.continuousAt),?_⟩
      filter_upwards [h] with z hz
      intro hn
      rw [(hz hn).2.2,mul_sub,mul_comm ((z-p)^3),div_mul_cancel₀ _ (pow_ne_zero 3 (sub_ne_zero.mpr hn))])
  refine ⟨a+b+c,by positivity,fun z hz ε he h1 h => ?_⟩
  have t := za z hz ε he h1 h
  rw [pow_one] at t
  exact ⟨t.trans (div_le_div_of_nonneg_right (by linarith) he.le),
    (xb z hz ε he h1 h).trans (div_le_div_of_nonneg_right (by linarith) (by positivity)),
    (yc z hz ε he h1 h).trans (div_le_div_of_nonneg_right (by linarith) (by positivity))⟩

#print axioms threeShiftComplexOutsideN7
theorem threeShiftComplexOutside_expN7 {E : Type} [AddCommGroup E] (L : PeriodPair)
    (q : ℂ →+ E) (ker : ∀ z, q z = 0 ↔ z ∈ L.lattice) (K : Set ℂ) (hK : IsCompact K) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (N : ℕ), 0 < N → ∀ δ : ℝ, 0 < δ → δ ≤ 1 →
      ∀ a y : E, (¬ ∃ u : ℂ, q u = y-a ∧ ‖u‖ ≤ δ/(3*N)) →
      ∀ z ∈ K, q z = y-a →
      ‖tracePeriodZeta L z‖ ≤ C / (δ/(3*N)) ∧
      ‖℘[L] z‖ ≤ C / (δ/(3*N))^2 ∧ ‖℘'[L] z‖ ≤ C / (δ/(3*N))^3 := by
  obtain ⟨C,hC,h⟩ := threeShiftComplexOutsideN7 L K hK
  refine ⟨C,hC,?_⟩
  intro N hn δ hd h1 a y miss z hz he
  have hN : (1 : ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
  apply h z hz _ (by positivity) ((div_le_iff₀ (by positivity)).mpr (by linarith))
  intro p hp
  exact le_of_not_gt fun lt => miss ⟨z-p,by rw [map_sub,he,(ker p).mpr hp,sub_zero],lt.le⟩

#print axioms threeShiftComplexOutside_expN7
end Q484.MixedSlots

