import JActualNative17V11frameunit
import JActualNative17V11uniformN
namespace Q484.Native1421
open Q484.HeightGrid PowerSeries
theorem hpOrbitFrame17
    {K I J : Type} [NormedField K] [CompleteSpace K]
    [IsUltrametricDist K] [Fintype I] [Fintype J]
    (P : PowerSeries K) (e : K → K)
    (he : e 0 = 1) (hP : constantCoeff P = 1)
    (B C R : ℝ) (hb : 0 < B) (hc : 0 < C) (hr : 0 < R)
    (h : ∀ n, ‖P.coeff n‖ ≤ B^n ∧ ‖(P⁻¹).coeff n‖ ≤ B^n)
    (heinv : ∀ x : K, ‖x‖ < R → e x * e (-x) = 1)
    (p : ℕ) (hp : ‖(p : K)‖ < 1)
    (l : I → K) (g : I → J → K) (q : J → K)
    (hq : ∀ j, B * ‖q j‖ < 1) (hqc : ∀ j, ‖q j‖ ≤ C) :
    ∃ s : ℕ, ∀ m : ℕ, p ^ s ∣ m → ∀ N : ℕ, ‖(N : K)‖ = 1 →
      ∀ a : ℕ, ∀ i : I, ∀ j : J,
      let z := (m : K) * ((a : K) / (N : K)) * l i
      let t := (m : K) * ((a : K) / (N : K)) * g i j
      hValue P z ≠ 0 ∧ hValue P (q j) ≠ 0 ∧ hValue P (z + q j) ≠ 0 ∧
      hpRegularFrame (hValue P) e z t (q j) ≠ 0 ∧
      hpRegularFrame (hValue P) e 0 0 (q j) = 1 := by
  have hrad : 0 < min (1 / B) (R / C) := lt_min (div_pos one_pos hb) (div_pos hr hc)
  obtain ⟨s, hs⟩ := uniformDiskShiftAllN17 p l g (min (1 / B) (R / C)) hp hrad
  refine ⟨s, ?_⟩
  intro m hm N hN a i j
  let z := (m : K) * ((a : K) / (N : K)) * l i
  let t := (m : K) * ((a : K) / (N : K)) * g i j
  have hz' : ‖z‖ < min (1 / B) (R / C) := by simpa only [one_smul] using (hs m hm N hN a 1).1 i
  have ht' : ‖t‖ < min (1 / B) (R / C) := by simpa only [one_smul] using (hs m hm N hN a 1).2 i j
  have hz : B * ‖z‖ < 1 := by
    rw [mul_comm]
    exact (lt_div_iff₀ hb).mp (lt_of_lt_of_le hz' (min_le_left _ _))
  have ht : ‖t‖ * C < R := (lt_div_iff₀ hc).mp (lt_of_lt_of_le ht' (min_le_right _ _))
  have harg : ‖-t * q j‖ < R := by
    rw [norm_mul, norm_neg]
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left (hqc j) (norm_nonneg t)) ht
  have hex : e (-t * q j) ≠ 0 := by
    intro hzero
    have hinv := heinv (-t * q j) harg
    rw [hzero,zero_mul] at hinv
    exact zero_ne_one hinv
  obtain ⟨hz0, hq0, hzq0, hframe, horigin, _⟩ :=
    hpRegularFrame_units17 P e he hP hb.le h z t (q j) hz (hq j) hex
  exact ⟨hz0,hq0,hzq0,hframe,horigin⟩
#print axioms hpOrbitFrame17
end Q484.Native1421
