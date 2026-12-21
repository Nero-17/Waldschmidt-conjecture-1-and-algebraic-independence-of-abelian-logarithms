import JActualMilneInteriorBudget
namespace Q484.Spectral
open Filter Real Topology

theorem milneSampleRate {S W : Finset (ℝ × ℝ)} {N h : ℕ} {r rate M C flux : ℝ}
    (sample : boundary25Sample S W N h rate M C flux) (hle : r ≤ rate) :
    boundary25Sample S W N h r M C flux := by
  obtain ⟨I,fi,site,D,fd,A,fa,leg,pos,bits,inj,chamber,hM,
    ⟨Y,V,hy,hv,sign,bij,⟨B,E,heq,hB,hE,hden⟩,cost⟩,hf⟩ := sample
  refine ⟨I,fi,site,D,fd,A,fa,leg,pos,bits,inj,chamber,hM,
    ⟨Y,V,hy,hv,sign,bij,⟨B,E,heq,?_,?_,hden⟩,cost⟩,hf⟩
  · intro w
    obtain ⟨p,hp⟩ := hB w
    have hscale := mul_le_mul_of_nonneg_right hle (Nat.cast_nonneg N)
    have hexp := Nat.ceil_mono hscale
    refine ⟨(2 : ℤ) ^ (⌈rate * N⌉₊ - ⌈r * N⌉₊) * p, ?_⟩
    rw [hp, Int.cast_mul, Int.cast_pow, Int.cast_ofNat,
      ← mul_assoc, ← pow_add, Nat.add_sub_of_le hexp]
  · intro w
    exact (hE w).trans (Real.rpow_le_rpow_of_exponent_le (by norm_num)
      (neg_le_neg (mul_le_mul_of_nonneg_right hle (Nat.cast_nonneg N))))

theorem milneSampleIntegerRate {S W : Finset (ℝ × ℝ)} {N h : ℕ → ℕ}
    {rate M flux : ℕ → ℝ} {C : ℝ} (hr : Tendsto rate atTop atTop)
    (ev : ∀ᶠ R in atTop, boundary25Sample S W (N R) (h R) (rate R) (M R) C (flux R)) :
    ∃ k : ℕ → ℕ, Tendsto k atTop atTop ∧
      ∀ᶠ R in atTop, boundary25Sample S W (N R) (h R) (k R) (M R) C (flux R) := by
  refine ⟨fun R => ⌊rate R⌋₊,?_,?_⟩
  · apply tendsto_atTop.2
    intro n
    filter_upwards [hr.eventually (eventually_ge_atTop (n : ℝ))] with R hR
    exact Nat.le_floor hR
  · filter_upwards [ev,hr.eventually (eventually_ge_atTop (0 : ℝ))] with R hs hR
    exact milneSampleRate hs (Nat.floor_le hR)

end Q484.Spectral
