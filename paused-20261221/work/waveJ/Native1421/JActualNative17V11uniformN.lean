import JActualNative17V11orbitdisk
namespace Q484.Native1421
theorem uniformDiskShiftAllN17
    {K I J : Type*} [NormedField K] [IsUltrametricDist K] [Fintype I] [Fintype J]
    (p : ℕ) (l : I → K) (g : I → J → K) (R : ℝ)
    (hp : ‖(p : K)‖ < 1) (hR : 0 < R) :
    ∃ s : ℕ, ∀ m : ℕ, p ^ s ∣ m →
      ∀ N : ℕ, ‖(N : K)‖ = 1 → ∀ a k : ℕ,
      (∀ i : I, ‖k • ((m : K) * ((a : K) / (N : K)) * l i)‖ < R) ∧
      (∀ i : I, ∀ j : J, ‖k • ((m : K) * ((a : K) / (N : K)) * g i j)‖ < R) := by
  obtain ⟨s, hs⟩ := uniformDiskShift p 1 l g R hp (by simp) hR
  refine ⟨s, ?_⟩
  intro m hm N hN a k
  have hnorm (z : K) :
      ‖k • ((m : K) * ((a : K) / (N : K)) * z)‖ =
      ‖k • ((m : K) * ((a : K) / ((1 : ℕ) : K)) * z)‖ := by
    simp only [nsmul_eq_mul, norm_mul, norm_div, hN, Nat.cast_one, norm_one, div_one]
  obtain ⟨hl,hg⟩ := hs m hm a k
  exact ⟨fun i => (hnorm (l i)).trans_lt (hl i), fun i j => (hnorm (g i j)).trans_lt (hg i j)⟩

theorem hpOrbitUniformN17 {K G I J V W : Type} [NormedField K] [CharZero K]
    [IsUltrametricDist K] [AddCommGroup G] [Fintype I] [Fintype J] [Group V] [Group W]
    (p : ℕ) (hp : p.Prime) (hpK : ‖(p : K)‖ < 1)
    (R S : ℝ) (hR : 0 < R) (hS : 0 < S) (D U : Set K)
    (hD : ∀ x : K, ‖x‖ < R → x ∈ D) (hU : ∀ x : K, ‖x‖ < S → x ∈ U)
    (E : K → G) (e : K → K) (hE : E 0 = 0) (he : e 0 = 1)
    (hadd : ∀ x ∈ D, ∀ y ∈ D, x + y ∈ D → E (x+y) = E x + E y)
    (hmul : ∀ x ∈ U, ∀ y ∈ U, x + y ∈ U → e (x+y) = e x * e y)
    (l : I → K) (g : I → J → K) (u : I → V) (v : I → J → W)
    (hu : ∀ i, IsOfFinOrder (u i)) (hv : ∀ i j, IsOfFinOrder (v i j))
    :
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
      (∀ j, N • pure j = 0) := by
  obtain ⟨s, hs⟩ := uniformDiskShiftAllN17 p l g (min R S) hpK (lt_min hR hS)
  obtain ⟨n₀, hn, hn'⟩ := residueCommonMultiple17 u v hu hv p s hp
  refine ⟨n₀, hn, ?_⟩
  intro m hm
  obtain ⟨hps, h1, h2⟩ := hn' m hm
  refine ⟨h1, h2, ?_⟩
  intro N hN hNK T pure ρ ht htp hr a
  have hdisk (k : ℕ) :
      (∀ i, k • ((m : K) * (a / (N : K)) * l i) ∈ D) ∧
      (∀ i j, k • ((m : K) * (a / (N : K)) * g i j) ∈ U) := by
    obtain ⟨hl, hg⟩ := hs m hps N hNK a k
    exact ⟨fun i => hD _ (lt_of_lt_of_le (hl i) (min_le_left _ _)),
      fun i j => hU _ (lt_of_lt_of_le (hg i j) (min_le_right _ _))⟩
  exact ⟨hdisk, hpLocal_division D U E e hE he hadd hmul N m a hN l g T pure ρ ht htp hr
    (fun i k _ => (hdisk k).1 i) (fun i j k _ => (hdisk k).2 i j)⟩
#print axioms hpOrbitUniformN17
end Q484.Native1421
