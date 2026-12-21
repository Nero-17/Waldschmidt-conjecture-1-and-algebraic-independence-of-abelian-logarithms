import JActualNative17HPFactor
namespace Q484.Native1421
open PowerSeries
theorem hpSeries_common_disk {T K : Type} [NormedField K] [IsUltrametricDist K]
    (P Q : T → PowerSeries K)
    (hP : ∀ t, constantCoeff (P t) = 1) (hQ : ∀ t, constantCoeff (Q t) = 1)
    {A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hp : ∀ t n, ‖coeff n (P t)‖ ≤ A^n) (hq : ∀ t n, ‖coeff n (Q t)‖ ≤ B^n) :
    let D := max 1 (max A B)
    ∃ R : ℝ, 0 < R ∧ (∀ q : K, ‖q‖ < R → D * ‖q‖ < 1) ∧
      ∀ t n, ‖coeff n (P t * Q t)‖ ≤ D^n ∧ ‖coeff n (P t * Q t)⁻¹‖ ≤ D^n := by
  intro D
  have hd : 0 < D := zero_lt_one.trans_le (le_max_left _ _)
  refine ⟨1 / D,by positivity,?_,?_⟩
  · intro q hq'
    rw [mul_comm]
    exact (lt_div_iff₀ hd).mp hq'
  · intro t n
    have ha : A ≤ D := (le_max_left _ _).trans (le_max_right _ _)
    have hb : B ≤ D := (le_max_right _ _).trans (le_max_right _ _)
    obtain ⟨hm,hi⟩ := hpSeries_factor_bound (P t) (Q t) (hP t) (hQ t) hd.le
      (fun i => (hp t i).trans (pow_le_pow_left₀ hA ha i))
      (fun i => (hq t i).trans (pow_le_pow_left₀ hB hb i))
    exact ⟨hm n,hi n⟩

#print axioms hpSeries_common_disk
end Q484.Native1421
