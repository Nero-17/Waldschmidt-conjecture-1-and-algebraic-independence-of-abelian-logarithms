import Q484.MixedSlots.ThreeGridManyRateN6
import Q484.FourierCut.FiniteCover
import Q484.FourierCut.PoleScale
namespace Q484.ChartPhysical
open Q484.FourierCut Q484.Scales Q484.Arch Metric Filter
open scoped PeriodPair
set_option maxHeartbeats 1600000
theorem threeGridRadiusN6 {ι : Type} [Fintype ι] {d p : ℕ}
    (pp : ι → PeriodPair) (z w : ι → (Fin d → ℂ) →ₗ[ℂ] ℂ)
    (K : Fin p → Set (Fin d → ℂ)) (hk : ∀ i, IsCompact (K i))
    (hcover : complexCube d ⊆ ⋃ i, K i)
    (δ : Fin p → ℝ) (hδ : ∀ i, 0 < δ i)
    (h : Fin p → (Fin d → ℂ) → ℂ)
    (hh : ∀ i, AnalyticOnNhd ℂ (h i) (cthickening (δ i) (K i)))
    (g : Fin p → (Fin d → ℂ) → ι × Fin 3 → ℂ)
    (hg : ∀ i j, AnalyticOnNhd ℂ (fun y => g i y j) (cthickening (δ i) (K i)))
    (clear : ∀ i, ∀ y ∈ cthickening (δ i) (K i), h i y ≠ 0 →
      ∀ j, g i y j = threeGridManyVectorN6 pp z w y j * h i y ^ 3)
    {m D : ℕ → ℕ} (scale : PaperScale m D) {u : ℝ} (hu : 0 ≤ u) :
    ∀ᶠ n in atTop, let x := smoothR (m n)
    let η := (x ^ u)⁻¹
    ∀ ε : ℝ, 0 < ε →
      generatorBalls (threeGridManyVectorN6 pp z w) (siteDomain ε (localPole K h η))
        η (x ^ (u+1))⁻¹ ((2:ℝ)^⌈x^2⌉₊) := by
  obtain ⟨C,A,hC,balls⟩ := finite_generators K hk hcover δ hδ (fun _ => 3)
    (threeGridManyVectorN6 pp z w) g h hh hg (by
      intro i y hy hn j
      rw [clear i y hy hn j]
      exact (mul_div_cancel_right₀ _ (pow_ne_zero 3 hn)).symm)
  filter_upwards [pole_scale_bound scale hC hu A,
    (smooth_top.comp scale.m_top).eventually (eventually_ge_atTop 1)] with n hscale hx
  intro x η ε hε
  change 1 ≤ x at hx
  have hx0 : 0 < x := zero_lt_one.trans_le hx
  have hη : 0 < η := by unfold η; positivity
  have hη1 : η ≤ 1 := inv_le_one_of_one_le₀ (Real.one_le_rpow hx hu)
  obtain ⟨_,_,ball⟩ := balls ε η hε hη hη1
  intro a ha
  obtain ⟨han,hb⟩ := ball a ha
  exact ⟨fun j y hy => han j y (closedBall_subset_closedBall hscale.2.1 hy),
    fun y hy j => (hb y (closedBall_subset_closedBall hscale.2.1 hy) j).trans hscale.2.2⟩
#print axioms threeGridRadiusN6
end Q484.ChartPhysical
