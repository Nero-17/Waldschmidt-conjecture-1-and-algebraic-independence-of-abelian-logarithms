import Q484.CrystalFull.JetLongSeries
namespace Q484.ChartPhysical
open Q484.CrystalFull PowerSeries
set_option maxHeartbeats 2200000

theorem threeGridPlaceLongN6 {R K : Type*} [CommRing R] [NormedField K] [CharZero K]
    [CompleteSpace K] (ι : R →+* K) (hι : ∀ a, ‖ι a‖ ≤ 1)
    (ultra : ∀ a b : K, ‖a+b‖ ≤ max ‖a‖ ‖b‖) (u : K) (hu : ‖u‖ < 1)
    (ev : PowerSeries R →+* K)
    (hs : ∀ s : PowerSeries R, HasSum (fun n : ℕ => ι (coeff n s) * u^n) (ev s))
    (a₁ a₃ b₂ x y d : PowerSeries R) :
    let z := jetLongNumerator a₁ a₃ b₂ x y d
    let e₀ := ι.comp (constantCoeff : PowerSeries R →+* R)
    ∀ e ∈ ({e₀,ev} : Set (PowerSeries R →+* K)),
      (∀ s : PowerSeries R, ‖e s‖ ≤ 1) ∧
      ∀ i : Fin 3,
        ‖(![e x + e b₂ / 12, 2 * e y + e a₁ * e x + e a₃, e d + e a₁ / 2] : Fin 3 → K) i‖ ≤
          ‖(12:K)⁻¹‖ ∧ ‖e (z i)‖ ≤ 1 := by
  intro z e₀ e he
  have integral (s : PowerSeries R) : ‖e s‖ ≤ 1 := by
    rcases he with h | h
    · rw [h]
      exact hι _
    · have eq : e = ev := h
      rw [eq]
      apply le_of_tendsto (hs s).norm
      apply Filter.Eventually.of_forall
      intro t
      induction t using Finset.induction_on with
      | empty => simp
      | @insert n t hn ih =>
        rw [Finset.sum_insert hn]
        apply (ultra _ _).trans
        apply max_le _ ih
        rw [norm_mul,norm_pow]
        exact mul_le_one₀ (hι _) (pow_nonneg (norm_nonneg _) _)
          (pow_le_one₀ (norm_nonneg _) hu.le)
  refine ⟨integral,fun i => ⟨?_,integral _⟩⟩
  rw [← jetLong_specialize e a₁ a₃ b₂ x y d]
  change ‖e (z i) / 12‖ ≤ _
  rw [div_eq_mul_inv,norm_mul]
  exact mul_le_of_le_one_left (norm_nonneg _) (integral _)
#print axioms threeGridPlaceLongN6
end Q484.ChartPhysical
