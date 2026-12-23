import Mathlib
namespace Q484.Native1421

theorem hpLocal_multiple {K G : Type} [Field K] [AddCommGroup G]
    (D : Set K) (exp : K → G) (hzero : exp 0 = 0)
    (hadd : ∀ x ∈ D, ∀ y ∈ D, x + y ∈ D → exp (x+y) = exp x + exp y)
    (x : K) (N : ℕ) (hd : ∀ k : ℕ, k ≤ N → k • x ∈ D) :
    exp (N • x) = N • exp x := by
  induction N with
  | zero => simp [hzero]
  | succ n ih =>
    have hx : x ∈ D := by simpa using hd 1 (by omega)
    have hs := hd (n+1) le_rfl
    rw [succ_nsmul] at hs
    rw [succ_nsmul, hadd _ (hd n (by omega)) x hx hs,
      ih (fun k hk => hd k (by omega)),succ_nsmul]

theorem hpLocal_power {K : Type} [Field K]
    (D : Set K) (exp : K → K) (hzero : exp 0 = 1)
    (hadd : ∀ x ∈ D, ∀ y ∈ D, x + y ∈ D → exp (x+y) = exp x * exp y)
    (x : K) (N : ℕ) (hd : ∀ k : ℕ, k ≤ N → k • x ∈ D) :
    exp (N • x) = exp x ^ N := by
  induction N with
  | zero => simp [hzero]
  | succ n ih =>
    have hx : x ∈ D := by simpa using hd 1 (by omega)
    have hs := hd (n+1) le_rfl
    rw [succ_nsmul] at hs
    rw [succ_nsmul, hadd _ (hd n (by omega)) x hx hs,
      ih (fun k hk => hd k (by omega)),pow_succ]

theorem hpLocal_division {K G I J : Type} [Field K] [CharZero K] [AddCommGroup G]
    (D U : Set K) (E : K → G) (e : K → K)
    (hE : E 0 = 0) (he : e 0 = 1)
    (hadd : ∀ x ∈ D, ∀ y ∈ D, x + y ∈ D → E (x+y) = E x + E y)
    (hmul : ∀ x ∈ U, ∀ y ∈ U, x + y ∈ U → e (x+y) = e x * e y)
    (N n₀ a : ℕ) (hN : 0 < N) (l : I → K) (g : I → J → K)
    (T : I → G) (pure : Fin 2 → G) (ρ : I → J → K)
    (ht : ∀ i, N • T i = 0) (hp : ∀ j, N • pure j = 0) (hr : ∀ i j, ρ i j ^ N = 1)
    (hd : ∀ i (k : ℕ), k ≤ N → k • ((n₀:K) * (a / (N:K)) * l i) ∈ D)
    (hu : ∀ i j (k : ℕ), k ≤ N → k • ((n₀:K) * (a / (N:K)) * g i j) ∈ U) :
    (∀ i, N • (T i + E ((n₀:K) * (a / (N:K)) * l i)) = E ((n₀:K) * a * l i)) ∧
    (∀ i j, (ρ i j * e ((n₀:K) * (a / (N:K)) * g i j)) ^ N = e ((n₀:K) * a * g i j)) ∧
    (∀ j, N • pure j = 0) := by
  have hn : (N:K) ≠ 0 := by exact_mod_cast hN.ne'
  have clear (v : K) : N • ((n₀:K) * (a / (N:K)) * v) = (n₀:K) * a * v := by
    rw [nsmul_eq_mul]
    field_simp
  refine ⟨?_,?_,hp⟩
  · intro i
    rw [smul_add,ht,zero_add,← hpLocal_multiple D E hE hadd _ N (hd i),clear]
  · intro i j
    rw [mul_pow,hr,one_mul,← hpLocal_power U e he hmul _ N (hu i j),clear]

#print axioms hpLocal_division
end Q484.Native1421
