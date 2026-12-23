import JActualNative17V11orbitframe
namespace Q484.Native1421
open Q484.HeightGrid PowerSeries
theorem hpOrbitRatio17 {K G I J V W : Type} [NormedField K] [CharZero K] [CompleteSpace K]
    [IsUltrametricDist K] [AddCommGroup G] [Fintype I] [Fintype J] [Group V] [Group W]
    (p : ℕ) (hp : p.Prime) (hpK : ‖(p : K)‖ < 1)
    (R S : ℝ) (hR : 0 < R) (hS : 0 < S) (D U : Set K)
    (hD : ∀ x : K, ‖x‖ < R → x ∈ D) (hU : ∀ x : K, ‖x‖ < S → x ∈ U)
    (E : K → G) (e : K → K) (hE : E 0 = 0) (he : e 0 = 1)
    (hadd : ∀ x ∈ D, ∀ y ∈ D, x + y ∈ D → E (x+y) = E x + E y)
    (hmul : ∀ x ∈ U, ∀ y ∈ U, x + y ∈ U → e (x+y) = e x * e y)
    (l : I → K) (g : I → J → K) (u : I → V) (v : I → J → W)
    (hu : ∀ i, IsOfFinOrder (u i)) (hv : ∀ i j, IsOfFinOrder (v i j))
    (P : PowerSeries K) (hP : constantCoeff P = 1)
    (B C : ℝ) (hb : 0 < B) (hc : 0 < C)
    (h : ∀ n, ‖P.coeff n‖ ≤ B^n ∧ ‖(P⁻¹).coeff n‖ ≤ B^n)
    (heinv : ∀ x : K, ‖x‖ < S → e x * e (-x) = 1)
    (q : J → K) (hq : ∀ j, B * ‖q j‖ < 1) (hqc : ∀ j, ‖q j‖ ≤ C) :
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
      ∀ i : I, ∀ j : J,
      let z := (m : K) * ((a : K) / (N : K)) * l i
      let t := (m : K) * ((a : K) / (N : K)) * g i j
      let F := hpRegularFrame (hValue P) e z t (q j)
      F ≠ 0 ∧ hpRegularFrame (hValue P) e 0 0 (q j) = 1 ∧
      ∀ ξ : K, ξ ^ N = 1 →
        (ξ * ρ i j * e t * F / F) ^ N = e ((m : K) * a * g i j) := by
  obtain ⟨n₀, hn, horbit⟩ :=
    hpOrbitUniformN17 p hp hpK R S hR hS D U hD hU E e hE he hadd hmul l g u v hu hv
  obtain ⟨s, hframe⟩ :=
    hpOrbitFrame17 P e he hP B C S hb hc hS h heinv p hpK l g q hq hqc
  refine ⟨n₀ * p ^ s, Nat.mul_pos hn (pow_pos hp.pos s), ?_⟩
  intro m hm
  obtain ⟨hu', hv', horb⟩ := horbit m (dvd_trans (dvd_mul_right _ _) hm)
  have hps : p ^ s ∣ m := dvd_trans (dvd_mul_left _ _) hm
  refine ⟨hu', hv', ?_⟩
  intro N hN hNK T pure ρ ht htp hr a
  obtain ⟨hdisk, hdiv, hpow, hpure⟩ := horb N hN hNK T pure ρ ht htp hr a
  refine ⟨hdisk, hdiv, hpow, hpure, ?_⟩
  intro i j
  obtain ⟨_, _, _, hf, hzero⟩ := hframe m hps N hNK a i j
  refine ⟨hf, hzero, ?_⟩
  intro ξ hξ
  rw [mul_div_cancel_right₀ _ hf, mul_assoc ξ, mul_pow, hξ, one_mul]
  exact hpow i j

#print axioms hpOrbitRatio17
end Q484.Native1421
