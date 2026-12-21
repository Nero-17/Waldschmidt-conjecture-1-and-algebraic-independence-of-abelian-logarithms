import JAINSevenSection
namespace Q484.AddGauss
theorem jaiNSeven_section_translation {L V G : Type*} [NontriviallyNormedField L] [IsUltrametricDist L]
    [NormedAddCommGroup V] [NormedSpace L V] [IsUltrametricDist V] [AddCommGroup G]
    (F : V → V → V) (e : V → V) (decode : V → G) (s : ℝ)
    (he : e 0 = 0) (hd : decode 0 = 0)
    (law : ∀ x y, ‖x‖ ≤ s → ‖y‖ ≤ s → e (x+y) = F (e x) (e y))
    (add : ∀ x y, ‖x‖ ≤ s → ‖y‖ ≤ s →
      decode (F (e x) (e y)) = decode (e x) + decode (e y))
    (u : G → V) (hzero : u 0 = 0) (B : ℝ) (hB : 0 ≤ B)
    (herr : ∀ x y, ‖u (x + y) - (u x + u y)‖ ≤ B)
    (p : ℕ) (prime : p.Prime) (hp : ‖(p : L)‖ < 1)
    (T : G) (N : ℕ) (hT : N • T = 0) (hN : ¬ p ∣ N) :
    ‖u T‖ ≤ B ∧ ∀ v : V, ‖v‖ ≤ s → ∀ j : ℤ,
      ‖((j : L) / (N : L)) • v‖ ≤ s ∧
      T + decode (e (((j : L) / (N : L)) • v)) =
        T + j • decode (e ((N : L)⁻¹ • v)) ∧
      N • (T + decode (e (((j : L) / (N : L)) • v))) = j • decode (e v) := by
  exact jahNSeven_translation_prime_to_p (L := L) F e decode s he hd law add u B
    (n7_section_multiple_bound u hzero B hB herr) p prime hp T N hT hN
end Q484.AddGauss
