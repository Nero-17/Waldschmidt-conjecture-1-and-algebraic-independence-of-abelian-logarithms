import Q484.HeightComplex.ModeDataActual
import Q484.Scales.LogScale

noncomputable section
namespace Q484.Height.FW
open ComplexFactor MarkedProjection Q484.CompareFull Q484.Scales Filter
set_option maxHeartbeats 1200000
variable {I : Type} {K : I → Type} {n : ℕ}

/-- Fixed geometric data shared by all frequencies and all scales. -/
structure ManyModeData (E : I → EllipticChart K) (e : AnalyticIndex K ≃ Fin n)
    (P₀ : Matrix (Fin n) (Fin n) ℂ) (periods : I → Periods) (S : I → Finset ℂ) where
  Λ : I → ℤ × ℤ →+ ℂ
  η : I → ℤ × ℤ →+ ℂ
  sigma : ∀ i, SigmaPeriods (E i).S (Λ i) (η i)
  columns : ∀ i (r : Fin 2) (j : Fin n),
      P₀ j (e (some (.inl (i,r)))) =
        (if j = e (some (.inl (i,0))) then Λ i (if r = 0 then (1,0) else (0,1)) else 0) +
        (if j = e (some (.inl (i,1))) then η i (if r = 0 then (1,0) else (0,1)) else 0)
  period_eq : ∀ i k, Λ i k = period (periods i) k
  zeros : ∀ i z, (E i).S z = 0 → ∃ k, z = period (periods i) k
  origin : ∀ i, 0 ∈ S i
  marks : ∀ i j, -(E i).q i j ∈ S i
  domain : I → Set ℂ
  compact : ∀ i, IsCompact (domain i)
  representative : ∀ i z, ∃ k, z + Λ i k ∈ domain i
  gap : I → ℝ
  positive : ∀ i, 0 < gap i
  separated : ∀ i, ∀ u ∈ S i, ∀ v ∈ S i, ∀ k : ℤ × ℤ,
    u ≠ v ∨ k ≠ 0 → gap i ≤ ‖u-v-period (periods i) k‖

theorem ManyModeData.eventuallyHyp [Fintype I] [∀ i, Fintype (K i)]
    {E : I → EllipticChart K} {e : AnalyticIndex K ≃ Fin n}
    {P₀ : Matrix (Fin n) (Fin n) ℂ} {periods : I → Periods} {S : I → Finset ℂ}
    (data : ManyModeData E e P₀ periods S) (hP : IsUnit P₀.det) (v : ℕ) (hv : 1 ≤ v) :
    ∃ cost : I → ℝ, (∀ i, 0 ≤ cost i) ∧ ∀ᶠ m : ℕ in atTop,
      let R := smoothR m
      let r := (R^v)⁻¹
      ∀ i (u : BoundedFrequency n m), Hyp (periods i) (S i)
        (factor (E i) i (modeA P₀ u e i) (modeB P₀ u e i) (modeH u e i)) r
        (Real.exp (cost i * m/r)) := by
  choose C hC h using fun i => modeHyp (E i) i (periods i) (S i) P₀ e hP (data.Λ i) (data.η i)
    (data.sigma i) (data.columns i) (data.period_eq i) (data.zeros i) (data.origin i) (data.marks i)
    (data.domain i) (data.compact i) (data.representative i)
  refine ⟨fun i => 2*C i*C i + Fintype.card (K i)*C i, fun i => ?_, ?_⟩
  · have := hC i
    positivity
  simp only [eventually_all]
  intro i
  filter_upwards [smooth_top.eventually (eventually_ge_atTop 1),
    smooth_top.eventually (eventually_ge_atTop (data.gap i / 4)⁻¹)] with m hm hg
  intro u
  let R := smoothR m
  let r := (R^v)⁻¹
  have hg' := data.positive i
  have hR : 1 ≤ R := hm
  have hr : 0 < r := by unfold r; positivity
  have hs : r ≤ data.gap i / 4 := by
    apply (inv_le_comm₀ (by positivity : 0 < R^v) (by positivity : 0 < data.gap i/4)).mpr
    exact hg.trans (by simpa only [pow_one] using pow_le_pow_right₀ hR hv)
  apply h i u r ⟨hr, inv_le_one_of_one_le₀ (one_le_pow₀ hR)⟩
  intro a ha b hb k hk
  exact (show 2*r < data.gap i by linarith).trans_le (data.separated i a ha b hb k hk)

#print axioms ManyModeData.eventuallyHyp
end Q484.Height.FW

