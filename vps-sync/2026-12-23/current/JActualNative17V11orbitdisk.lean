import JActualNative17V11diskshift
import JActualNative17V11residue
import JActualNative17V11division
namespace Q484.Native1421
theorem hpOrbitDisk17 {K G I J V W : Type} [NormedField K] [CharZero K]
    [IsUltrametricDist K] [AddCommGroup G] [Fintype I] [Fintype J] [Group V] [Group W]
    (p N : ℕ) (hp : p.Prime) (hN : 0 < N) (hpK : ‖(p : K)‖ < 1) (hNK : ‖(N : K)‖ = 1)
    (R S : ℝ) (hR : 0 < R) (hS : 0 < S) (D U : Set K)
    (hD : ∀ x : K, ‖x‖ < R → x ∈ D) (hU : ∀ x : K, ‖x‖ < S → x ∈ U)
    (E : K → G) (e : K → K) (hE : E 0 = 0) (he : e 0 = 1)
    (hadd : ∀ x ∈ D, ∀ y ∈ D, x + y ∈ D → E (x+y) = E x + E y)
    (hmul : ∀ x ∈ U, ∀ y ∈ U, x + y ∈ U → e (x+y) = e x * e y)
    (l : I → K) (g : I → J → K) (u : I → V) (v : I → J → W)
    (hu : ∀ i, IsOfFinOrder (u i)) (hv : ∀ i j, IsOfFinOrder (v i j))
    (T : I → G) (pure : Fin 2 → G) (ρ : I → J → K)
    (ht : ∀ i, N • T i = 0) (htp : ∀ j, N • pure j = 0) (hr : ∀ i j, ρ i j ^ N = 1) :
    ∃ n₀ : ℕ, 0 < n₀ ∧ ∀ m : ℕ, n₀ ∣ m →
      (∀ i, u i ^ m = 1) ∧ (∀ i j, v i j ^ m = 1) ∧ ∀ a : ℕ,
      (∀ i, N • (T i + E ((m:K) * (a / (N:K)) * l i)) = E ((m:K) * a * l i)) ∧
      (∀ i j, (ρ i j * e ((m:K) * (a / (N:K)) * g i j)) ^ N = e ((m:K) * a * g i j)) ∧
      (∀ j, N • pure j = 0) := by
  obtain ⟨s, hs⟩ := uniformDiskShift p N l g (min R S) hpK hNK (lt_min hR hS)
  obtain ⟨n₀, hn, hn'⟩ := residueCommonMultiple17 u v hu hv p s hp
  refine ⟨n₀, hn, ?_⟩
  intro m hm
  obtain ⟨hps, h1, h2⟩ := hn' m hm
  refine ⟨h1, h2, ?_⟩
  intro a
  apply hpLocal_division D U E e hE he hadd hmul N m a hN l g T pure ρ ht htp hr
  · intro i k _
    exact hD _ (lt_of_lt_of_le ((hs m hps a k).1 i) (min_le_left _ _))
  · intro i j k _
    exact hU _ (lt_of_lt_of_le ((hs m hps a k).2 i j) (min_le_right _ _))
#print axioms hpOrbitDisk17
end Q484.Native1421
