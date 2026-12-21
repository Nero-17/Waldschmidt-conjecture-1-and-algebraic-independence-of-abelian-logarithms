import JPackFlexAffine
namespace Q484.N28
open Filter Topology
variable {K : Type} [NormedField K] [CharZero K]

theorem flex_normalize_directions {σ : Type} [Finite σ] (a w : σ → K)
    (hp : ‖(2 : K)‖ < 1) :
    ∃ n : ℕ, ∃ v : σ → K, (∀ i, v i = (2 : K)^n * w i) ∧
      (∀ i, ‖v i‖ ≤ 1) ∧ 0 < ‖(2 : K)^n‖ ∧
      ∀ δ : K, ‖δ‖ < ‖(2 : K)^n‖ →
        ‖δ / (2 : K)^n‖ < 1 ∧ a + δ • w = a + (δ / (2 : K)^n) • v := by
  have hpow := tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg _) hp
  have hev : ∀ i, ∀ᶠ n : ℕ in atTop, ‖(2 : K)^n * w i‖ ≤ 1 := by
    intro i
    have hlim : Tendsto (fun n : ℕ => ‖(2 : K)‖^n * ‖w i‖) atTop (𝓝 0) := by
      simpa using hpow.mul_const ‖w i‖
    filter_upwards [hlim.eventually (gt_mem_nhds zero_lt_one)] with n hn
    rw [norm_mul,norm_pow]
    exact hn.le
  obtain ⟨n,hn⟩ := (Filter.eventually_all.mpr hev).exists
  have hne : (2 : K)^n ≠ 0 := pow_ne_zero n (by norm_num)
  have hpos := norm_pos_iff.mpr hne
  refine ⟨n,fun i => (2 : K)^n * w i,fun _ => rfl,hn,hpos,?_⟩
  intro δ hδ
  constructor
  · rw [norm_div]
    exact (div_lt_one hpos).mpr hδ
  · funext i
    simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul]
    rw [← mul_assoc,div_mul_cancel₀ _ hne]

theorem flex_direction_disk (r u : K) (hp : ‖(2 : K)‖ < 1) :
    let C := flexDirection r u
    let w : Fin 5 → K := ![C.a₁,C.a₂,C.a₃,C.a₄,C.a₆]
    ∃ n : ℕ, ∃ v : Fin 5 → K, (∀ i, ‖v i‖ ≤ 1) ∧ 0 < ‖(2 : K)^n‖ ∧
      ∀ δ : K, ‖δ‖ < ‖(2 : K)^n‖ →
        ‖δ/(2 : K)^n‖ < 1 ∧ δ • w = (δ/(2 : K)^n) • v := by
  intro C w
  obtain ⟨n,v,_,hv,hpos,h⟩ := flex_normalize_directions 0 w hp
  refine ⟨n,v,hv,hpos,?_⟩
  intro δ hδ
  simpa using h δ hδ

end Q484.N28
