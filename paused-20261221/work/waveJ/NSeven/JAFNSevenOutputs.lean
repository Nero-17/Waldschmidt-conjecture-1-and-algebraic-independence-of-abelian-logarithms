import JADNSevenOutputs
namespace Q484.AddGauss

theorem jafNSeven_translation_unit {L V G : Type*} [NontriviallyNormedField L]
    [NormedAddCommGroup V] [NormedSpace L V] [IsUltrametricDist V] [AddCommGroup G]
    (F : V → V → V) (e : V → V) (decode : V → G) (s : ℝ)
    (he : e 0 = 0) (hd : decode 0 = 0)
    (law : ∀ x y, ‖x‖ ≤ s → ‖y‖ ≤ s → e (x+y) = F (e x) (e y))
    (add : ∀ x y, ‖x‖ ≤ s → ‖y‖ ≤ s →
      decode (F (e x) (e y)) = decode (e x) + decode (e y))
    (coord : G → V) (B : ℝ)
    (bound : ∀ (T : G) (N : ℕ), N • T = 0 → ‖(N : L)‖ = 1 → ‖N • coord T‖ ≤ B)
    (T : G) (N : ℕ) (hT : N • T = 0) (hN : ‖(N : L)‖ = 1) :
    ‖coord T‖ ≤ B ∧ ∀ v : V, ‖v‖ ≤ s → ∀ j : ℤ,
      ‖((j : L) / (N : L)) • v‖ ≤ s ∧
      T + decode (e (((j : L) / (N : L)) • v)) =
        T + j • decode (e ((N : L)⁻¹ • v)) ∧
      N • (T + decode (e (((j : L) / (N : L)) • v))) = j • decode (e v) := by
  constructor
  · have b := bound T N hT hN
    rw [← Nat.cast_smul_eq_nsmul L, norm_smul, hN, one_mul] at b
    exact b
  · intro v hv j
    obtain ⟨inside, image, torsion⟩ :=
      (jadNSeven_decode_division (L := L) F e decode s he hd law add v hv N hN).2.2 j
    exact ⟨inside, congrArg (fun z => T + z) image, torsion T hT⟩
end Q484.AddGauss
