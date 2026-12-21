import JActualNative17V11division

namespace Q484.Native1421

theorem hpUniqueLift17 {G H : Type} [AddCommGroup G] [AddCommGroup H]
    (π : G →+ H) (N : ℕ) (hN : 0 < N)
    (hker : ∀ x : G, π x = 0 → ∀ n : ℕ, 0 < n → n • x = 0 → x = 0)
    {x y : G} (hπ : π x = π y) (hm : N • x = N • y) : x = y := by
  apply sub_eq_zero.mp
  refine hker (x - y) (by rw [map_sub, hπ, sub_self]) N hN ?_
  · rw [smul_sub, hm, sub_self]


theorem hpFixedLift17 {G H : Type} [AddCommGroup G] [AddCommGroup H]
    (π : G →+ H) (N : ℕ) (hN : 0 < N)
    (hker : ∀ x : G, π x = 0 → ∀ n : ℕ, 0 < n → n • x = 0 → x = 0)
    (σ : G →+ G) {x y : G} (hxy : N • x = y)
    (hπ : π (σ x) = π x) (hy : σ y = y) : σ x = x := by
  apply hpUniqueLift17 π N hN hker hπ
  rw [← map_nsmul, hxy, hy]

/-- The splitting input is only needed on the projected division fibre.
The vector coordinates are recovered by uniqueness. -/
theorem hpDivisionFieldLift17 {K G H I J S : Type} [Field K] [CharZero K]
    [AddCommGroup G] [AddCommGroup H]
    (D U : Set K) (E : K → G) (e : K → K)
    (hE : E 0 = 0) (he : e 0 = 1)
    (hadd : ∀ x ∈ D, ∀ y ∈ D, x + y ∈ D → E (x+y) = E x + E y)
    (hmul : ∀ x ∈ U, ∀ y ∈ U, x + y ∈ U → e (x+y) = e x * e y)
    (N n₀ a : ℕ) (hN : 0 < N) (l : I → K) (g : I → J → K)
    (T : I → G) (pure : Fin 2 → G) (ρ : I → J → K)
    (ht : ∀ i, N • T i = 0) (hp : ∀ j, N • pure j = 0) (hr : ∀ i j, ρ i j ^ N = 1)
    (hd : ∀ i (k : ℕ), k ≤ N → k • ((n₀:K) * (a / (N:K)) * l i) ∈ D)
    (hu : ∀ i j (k : ℕ), k ≤ N → k • ((n₀:K) * (a / (N:K)) * g i j) ∈ U)
    (π : G →+ H)
    (hker : ∀ x : G, π x = 0 → ∀ n : ℕ, 0 < n → n • x = 0 → x = 0)
    (act : S → G →+ G) (base : S → H →+ H)
    (heq : ∀ σ x, π (act σ x) = base σ (π x))
    (hsplit : ∀ σ i x, N • x = π (E ((n₀:K) * a * l i)) → base σ x = x)
    (htors : ∀ σ x, N • x = (0 : H) → base σ x = x)
    (hfixed : ∀ σ i, act σ (E ((n₀:K) * a * l i)) = E ((n₀:K) * a * l i)) :
    (∀ σ i, act σ (T i + E ((n₀:K) * (a / (N:K)) * l i)) =
      T i + E ((n₀:K) * (a / (N:K)) * l i)) ∧
    (∀ σ j, act σ (pure j) = pure j) ∧
    (∀ i j, (ρ i j * e ((n₀:K) * (a / (N:K)) * g i j)) ^ N =
      e ((n₀:K) * a * g i j)) := by
  obtain ⟨hdiv, hroots, hpure⟩ :=
    hpLocal_division D U E e hE he hadd hmul N n₀ a hN l g T pure ρ ht hp hr hd hu
  refine ⟨?_, ?_, hroots⟩
  · intro σ i
    refine hpFixedLift17 π N hN hker (act σ) (hdiv i) ?_ (hfixed σ i)
    rw [heq]
    apply hsplit σ i
    rw [← map_nsmul, hdiv i]
  · intro σ j
    refine hpFixedLift17 π N hN hker (act σ) (hpure j) ?_ (map_zero _)
    rw [heq]
    apply htors σ
    rw [← map_nsmul, hpure j, map_zero]

theorem hpCoordinateDescent17 {F L G : Type} [Field F] [Field L] [Algebra F L]
    [AddCommGroup G] (M : IntermediateField F L)
    (act : (L ≃ₐ[F] L) → G →+ G) (coord : G → L)
    (heq : ∀ σ x, coord (act σ x) = σ (coord x))
    (hdesc : ∀ z : L, (∀ σ : L ≃ₐ[F] L, (∀ y : M, σ (y : L) = y) →
      σ z = z) → z ∈ M)
    (x : G) (hfixed : ∀ σ : L ≃ₐ[F] L, (∀ y : M, σ (y : L) = y) →
      act σ x = x) : coord x ∈ M := by
  apply hdesc
  intro σ hσ
  rw [← heq, hfixed σ hσ]

#print axioms hpUniqueLift17
#print axioms hpFixedLift17
#print axioms hpDivisionFieldLift17
#print axioms hpCoordinateDescent17
end Q484.Native1421

