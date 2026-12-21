import Q484.HeightComplex.PrincipalGrowth
import Q484.Scales.LogScale

noncomputable section
namespace Q484.Height.FW
open ComplexFactor MarkedProjection Q484.CompareFull Q484.Scales Filter
set_option maxHeartbeats 1200000
variable {I : Type} {K : I → Type} {n : ℕ}

/-- Fixed geometric data shared by all frequencies and all scales. -/
structure ModeData (E : EllipticChart K) (e : AnalyticIndex K ≃ Fin n)
    (P₀ : Matrix (Fin n) (Fin n) ℂ) (periods : Periods) (S : I → Finset ℂ) where
  Λ : ℤ × ℤ →+ ℂ
  η : ℤ × ℤ →+ ℂ
  sigma : SigmaPeriods E.S Λ η
  columns : ∀ i (r : Fin 2) (j : Fin n),
      P₀ j (e (some (.inl (i,r)))) =
        (if j = e (some (.inl (i,0))) then Λ (if r = 0 then (1,0) else (0,1)) else 0) +
        (if j = e (some (.inl (i,1))) then η (if r = 0 then (1,0) else (0,1)) else 0)
  period_eq : ∀ k, Λ k = period periods k
  zeros : ∀ z, E.S z = 0 → ∃ k, z = period periods k
  origin : ∀ i, 0 ∈ S i
  marks : ∀ i j, -E.q i j ∈ S i
  domain : Set ℂ
  compact : IsCompact domain
  representative : ∀ z, ∃ k, z + Λ k ∈ domain
  gap : ℝ
  positive : 0 < gap
  separated : ∀ i, ∀ u ∈ S i, ∀ v ∈ S i, ∀ k : ℤ × ℤ,
    u ≠ v ∨ k ≠ 0 → gap ≤ ‖u-v-period periods k‖

theorem ModeData.eventuallyHyp [∀ i, Fintype (K i)]
    {E : EllipticChart K} {e : AnalyticIndex K ≃ Fin n}
    {P₀ : Matrix (Fin n) (Fin n) ℂ} {periods : Periods} {S : I → Finset ℂ}
    (data : ModeData E e P₀ periods S) (hP : IsUnit P₀.det) (v : ℕ) (hv : 1 ≤ v) :
    ∃ cost : I → ℝ, (∀ i, 0 ≤ cost i) ∧ ∀ᶠ m : ℕ in atTop,
      let R := smoothR m
      let r := (R^v)⁻¹
      ∀ i (u : BoundedFrequency n m), Hyp periods (S i)
        (factor E i (modeA P₀ u e i) (modeB P₀ u e i) (modeH u e i)) r
        (Real.exp (cost i * m/r)) := by
  choose C hC h using fun i => modeHyp E i periods (S i) P₀ e hP data.Λ data.η
    data.sigma (data.columns i) data.period_eq data.zeros (data.origin i) (data.marks i)
    data.domain data.compact data.representative
  refine ⟨fun i => 2*C i*C i + Fintype.card (K i)*C i, fun i => ?_, ?_⟩
  · have := hC i
    positivity
  filter_upwards [smooth_top.eventually (eventually_ge_atTop 1),
    smooth_top.eventually (eventually_ge_atTop (data.gap / 4)⁻¹)] with m hm hg
  intro R r i u
  have hg' := data.positive
  have hR : 1 ≤ R := hm
  have hr : 0 < r := by unfold r; positivity
  have hs : r ≤ data.gap / 4 := by
    apply (inv_le_comm₀ (by positivity : 0 < R^v) (by positivity : 0 < data.gap/4)).mpr
    exact hg.trans (by simpa only [pow_one] using pow_le_pow_right₀ hR hv)
  apply h i u r ⟨hr, inv_le_one_of_one_le₀ (one_le_pow₀ hR)⟩
  intro a ha b hb k hk
  exact (show 2*r < data.gap by linarith).trans_le (data.separated i a ha b hb k hk)

end Q484.Height.FW
