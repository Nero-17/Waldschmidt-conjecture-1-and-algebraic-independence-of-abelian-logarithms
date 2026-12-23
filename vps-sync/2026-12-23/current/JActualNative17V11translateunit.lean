import JActualNative17V11uniformN
import JActualNative17V11frameunit
namespace Q484.Native1421
open Q484.HeightGrid PowerSeries
theorem hpOrbitTranslateUnit17 {K G I J V W : Type} [NormedField K] [CharZero K] [CompleteSpace K]
    [IsUltrametricDist K] [AddCommGroup G] [Fintype I] [Fintype J] [Group V] [Group W]
    (p : ℕ) (hp : p.Prime) (hpK : ‖(p : K)‖ < 1)
    (R S : ℝ) (hR : 0 < R) (hS : 0 < S) (D U : Set K)
    (hD : ∀ x : K, ‖x‖ < R → x ∈ D) (hU : ∀ x : K, ‖x‖ < S → x ∈ U)
    (E : K → G) (e : K → K) (hE : E 0 = 0) (he : e 0 = 1)
    (hadd : ∀ x ∈ D, ∀ y ∈ D, x + y ∈ D → E (x+y) = E x + E y)
    (hmul : ∀ x ∈ U, ∀ y ∈ U, x + y ∈ U → e (x+y) = e x * e y)
    (l : I → K) (g : I → J → K) (u : I → V) (v : I → J → W)
    (hu : ∀ i, IsOfFinOrder (u i)) (hv : ∀ i j, IsOfFinOrder (v i j))
    (P : G → PowerSeries K) (B : ℝ) (hb : 0 ≤ B)
    (htrans : ∀ N : ℕ, 0 < N → ‖(N : K)‖ = 1 →
      ∀ T : G, N • T = 0 → T ≠ 0 → ∀ z ∈ D,
      constantCoeff (P (T + E z)) = 1 ∧
      ∀ n, ‖(P (T + E z)).coeff n‖ ≤ B^n ∧ ‖((P (T + E z))⁻¹).coeff n‖ ≤ B^n)
    (q : J → K) (hq : ∀ j, B * ‖q j‖ < 1) :
    ∃ n₀ : ℕ, 0 < n₀ ∧ ∀ m : ℕ, n₀ ∣ m →
      (∀ i, u i ^ m = 1) ∧ (∀ i j, v i j ^ m = 1) ∧
      ∀ N : ℕ, 0 < N → ‖(N : K)‖ = 1 →
      ∀ (T : I → G) (pure : Fin 2 → G) (ρ : I → J → K),
      (∀ i, N • T i = 0) → (∀ j, N • pure j = 0) → (∀ i j, ρ i j ^ N = 1) →
      ∀ a : ℕ,
      (∀ k : ℕ, (∀ i, k • ((m : K) * (a / (N : K)) * l i) ∈ D) ∧
        (∀ i j, k • ((m : K) * (a / (N : K)) * g i j) ∈ U)) ∧
      (∀ i, N • (T i + E ((m:K) * (a / (N:K)) * l i)) = E ((m:K) * a * l i)) ∧
      (∀ i j, (ρ i j * e ((m:K) * (a / (N:K)) * g i j)) ^ N = e ((m:K) * a * g i j)) ∧
      (∀ j, N • pure j = 0) ∧
      ∀ i : I, T i ≠ 0 → ∀ j : J,
      let z := (m : K) * ((a : K) / (N : K)) * l i
      let t := (m : K) * ((a : K) / (N : K)) * g i j
      let H := hValue (P (T i + E z)) (q j)
      H ≠ 0 ∧ ∀ ξ : K, ξ ^ N = 1 →
        (ξ * ρ i j * e t * H / H) ^ N = e ((m : K) * a * g i j) := by
  obtain ⟨n₀, hn, horbit⟩ :=
    hpOrbitUniformN17 p hp hpK R S hR hS D U hD hU E e hE he hadd hmul l g u v hu hv
  refine ⟨n₀, hn, ?_⟩
  intro m hm
  obtain ⟨hu', hv', horb⟩ := horbit m hm
  refine ⟨hu', hv', ?_⟩
  intro N hN hNK T pure ρ ht htp hr a
  obtain ⟨hdisk, hdiv, hpow, hpure⟩ := horb N hN hNK T pure ρ ht htp hr a
  refine ⟨hdisk, hdiv, hpow, hpure, ?_⟩
  intro i hi j
  have hz : (m : K) * ((a : K) / (N : K)) * l i ∈ D := by
    simpa only [one_smul] using (hdisk 1).1 i
  obtain ⟨hP, hcoeff⟩ := htrans N hN hNK (T i) (ht i) hi _ hz
  have hf := (hValue_unit hP hcoeff hb (hq j)).1
  refine ⟨hf, ?_⟩
  intro ξ hξ
  rw [mul_div_cancel_right₀ _ hf, mul_assoc ξ, mul_pow, hξ, one_mul]
  exact hpow i j

#print axioms hpOrbitTranslateUnit17
end Q484.Native1421
