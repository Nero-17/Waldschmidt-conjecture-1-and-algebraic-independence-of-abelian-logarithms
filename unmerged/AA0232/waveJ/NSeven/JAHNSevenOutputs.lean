import JAFNSevenOutputs
namespace Q484.AddGauss

theorem jahNSeven_unit {L : Type*} [NontriviallyNormedField L] [IsUltrametricDist L]
    (p N : ℕ) (prime : p.Prime) (hp : ‖(p : L)‖ < 1) (hN : ¬ p ∣ N) :
    ‖(N : L)‖ = 1 := by
  have natBound (n : ℕ) : ‖(n : L)‖ ≤ 1 := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Nat.cast_succ]
      exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ih (norm_one.le))
  have intBound (n : ℤ) : ‖(n : L)‖ ≤ 1 := by
    cases n with
    | ofNat n => simpa using natBound n
    | negSucc n =>
      rw [show Int.negSucc n = -((↑(n+1 : ℕ)) : ℤ) by omega, Int.cast_neg,
        Int.cast_natCast, norm_neg]
      exact natBound (n+1)
  have cop : Nat.Coprime p N := prime.coprime_iff_not_dvd.mpr hN
  have bez := Nat.gcd_eq_gcd_ab p N
  rw [cop.gcd_eq_one, Nat.cast_one] at bez
  have eq := congrArg (fun z : ℤ => (z : L)) bez
  simp only [Int.cast_one, Int.cast_add, Int.cast_mul, Int.cast_natCast] at eq
  refine le_antisymm (natBound N) (le_of_not_gt ?_)
  intro hlt
  have small (x : L) (hx : ‖x‖ < 1) (k : ℤ) : ‖x * (k : L)‖ < 1 := by
    rw [norm_mul]
    exact (mul_le_of_le_one_right (norm_nonneg x) (intBound k)).trans_lt hx
  have h := (IsUltrametricDist.norm_add_le_max
    ((p : L) * (Nat.gcdA p N : L)) ((N : L) * (Nat.gcdB p N : L))).trans_lt
      (max_lt (small _ hp _) (small _ hlt _))
  rw [← eq, norm_one] at h
  exact lt_irrefl _ h

theorem jahNSeven_translation_prime_to_p {L V G : Type*} [NontriviallyNormedField L] [IsUltrametricDist L]
    [NormedAddCommGroup V] [NormedSpace L V] [IsUltrametricDist V] [AddCommGroup G]
    (F : V → V → V) (e : V → V) (decode : V → G) (s : ℝ)
    (he : e 0 = 0) (hd : decode 0 = 0)
    (law : ∀ x y, ‖x‖ ≤ s → ‖y‖ ≤ s → e (x+y) = F (e x) (e y))
    (add : ∀ x y, ‖x‖ ≤ s → ‖y‖ ≤ s →
      decode (F (e x) (e y)) = decode (e x) + decode (e y))
    (coord : G → V) (B : ℝ)
    (bound : ∀ (T : G) (N : ℕ), N • T = 0 → ‖N • coord T‖ ≤ B)
    (p : ℕ) (prime : p.Prime) (hp : ‖(p : L)‖ < 1)
    (T : G) (N : ℕ) (hT : N • T = 0) (hN : ¬ p ∣ N) :
    ‖coord T‖ ≤ B ∧ ∀ v : V, ‖v‖ ≤ s → ∀ j : ℤ,
      ‖((j : L) / (N : L)) • v‖ ≤ s ∧
      T + decode (e (((j : L) / (N : L)) • v)) =
        T + j • decode (e ((N : L)⁻¹ • v)) ∧
      N • (T + decode (e (((j : L) / (N : L)) • v))) = j • decode (e v) := by
  exact jafNSeven_translation_unit (L := L) F e decode s he hd law add coord B
    (fun t n ht _ => bound t n ht) T N hT (jahNSeven_unit p N prime hp hN)
end Q484.AddGauss
