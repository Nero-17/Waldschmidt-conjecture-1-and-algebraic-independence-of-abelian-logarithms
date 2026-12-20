import Q484.CrystalFull.JetInvariantRadius
import Q484.CrystalFull.JetEndpointInvariant
import Q484.CrystalFull.JetSliceHeight

namespace Q484.CrystalFull
open MvPowerSeries
variable {σ F K : Type*} [Fintype σ] [Field F] [NormedField K] [CharZero K]
  [IsUltrametricDist K] [CompleteSpace K]

set_option maxHeartbeats 1600000 in
theorem jetReceiving_radius (φ : F →+* K) {ρ A : ℝ} (hr : 0 < ρ) (ha : 1 ≤ A) :
    ∃ δ : ℝ, ∃ hδ : 0 < δ, δ ≤ 1 ∧
    ∀ (X Y b : MvPowerSeries (Option σ) F) (c : PowerSeries F) (v w : σ → PowerSeries F),
    JetSeriesBound ρ A (PowerSeries.map φ (jetZeroRestriction X)) →
    JetSeriesBound ρ A (PowerSeries.map φ (jetZeroRestriction Y)) →
    JetSeriesBound ρ A (PowerSeries.map φ (jetZeroRestriction b)) →
    JetSeriesBound ρ A (PowerSeries.map φ c) →
    (∀ j, JetSeriesBound ρ A (PowerSeries.map φ (v j))) →
    (∀ j, JetSeriesBound ρ A (PowerSeries.map φ (w j))) →
    (∀ j, pderiv (some j) X = Y*jetULift (v j)) →
    (∀ j, pderiv (some j) Y = (6*X^2-jetULift c)*jetULift (v j)) →
    (∀ j, pderiv (some j) b = X*jetULift (v j)+jetULift (w j)) →
    (mixedJetRadius ρ δ hr hδ).Bound (MvPowerSeries.map φ X) A ∧
    (mixedJetRadius ρ δ hr hδ).Bound (MvPowerSeries.map φ Y) A ∧
    (mixedJetRadius ρ δ hr hδ).Bound (MvPowerSeries.map φ b) A := by
  obtain ⟨δ,hδ,le,bound⟩ := jetInvariant_radius (σ := σ) (K := K) hr ha
  refine ⟨δ,hδ,le,?_⟩
  intro X Y b c v w hx hy hb hc hv hw dx dy db
  refine bound _ _ _ (PowerSeries.map φ c) (PowerSeries.map φ ∘ v) (PowerSeries.map φ ∘ w)
    ?_ ?_ ?_ hc hv hw ?_ ?_ ?_
  · rw [jetZeroRestriction_map]; exact hx
  · rw [jetZeroRestriction_map]; exact hy
  · rw [jetZeroRestriction_map]; exact hb
  · intro j
    rw [← jetMap_partial,dx,map_mul,map_jetULift]
    rfl
  · intro j
    simp only [← jetMap_partial,dy,map_mul,map_sub,map_ofNat,map_pow,map_jetULift,Function.comp_apply]
  · intro j
    simp only [← jetMap_partial,db,map_mul,map_add,map_jetULift,Function.comp_apply]

theorem jetSeriesBound_mem {ρ A : ℝ} (hr : 0 < ρ) {u : K} (hu : ‖u‖ < ρ)
    (v : PowerSeries K) (hv : JetSeriesBound ρ A v) : v ∈ jetConvergent u := by
  rw [mem_jetConvergent]
  have hb := jetULift_bound (σ := Unit) hr zero_lt_one v hv
  simpa only [zero_add,jetULift_coeff] using
    mixedJetSummable hr zero_lt_one _ hb 0 rfl u hu

end Q484.CrystalFull
