import JACNSevenOutputs
namespace Q484.AddGauss

theorem jadNSeven_decode_division {L V G : Type*} [NontriviallyNormedField L]
    [NormedAddCommGroup V] [NormedSpace L V] [IsUltrametricDist V] [AddCommGroup G]
    (F : V → V → V) (e : V → V) (decode : V → G) (s : ℝ)
    (he : e 0 = 0) (hd : decode 0 = 0)
    (law : ∀ x y, ‖x‖ ≤ s → ‖y‖ ≤ s → e (x+y) = F (e x) (e y))
    (add : ∀ x y, ‖x‖ ≤ s → ‖y‖ ≤ s →
      decode (F (e x) (e y)) = decode (e x) + decode (e y))
    (v : V) (hv : ‖v‖ ≤ s) (N : ℕ) (hN : ‖(N : L)‖ = 1) :
    ‖(N : L)⁻¹ • v‖ ≤ s ∧
    N • decode (e ((N : L)⁻¹ • v)) = decode (e v) ∧
    ∀ j : ℤ, ‖((j : L) / (N : L)) • v‖ ≤ s ∧
      decode (e (((j : L) / (N : L)) • v)) = j • decode (e ((N : L)⁻¹ • v)) ∧
      ∀ T : G, N • T = 0 →
        N • (T + decode (e (((j : L) / (N : L)) • v))) = j • decode (e v) := by
  have hn : (N : L) ≠ 0 := norm_pos_iff.mp (by rw [hN]; exact one_pos)
  have inside : ‖(N : L)⁻¹ • v‖ ≤ s := by
    simpa only [norm_smul, norm_inv, hN, inv_one, one_mul] using hv
  obtain ⟨ints,_,torsion⟩ :=
    jacNSeven_decode_multiples F e decode s he hd law add ((N : L)⁻¹ • v) inside
  have back : N • ((N : L)⁻¹ • v) = v := by
    rw [← Nat.cast_smul_eq_nsmul L, smul_inv_smul₀ hn]
  have image : N • decode (e ((N : L)⁻¹ • v)) = decode (e v) := by
    have h := (ints (N : ℤ)).2
    rw [natCast_zsmul, natCast_zsmul, back] at h
    exact h.symm
  refine ⟨inside,image,?_⟩
  intro j
  rw [div_eq_mul_inv, mul_smul, Int.cast_smul_eq_zsmul]
  refine ⟨(ints j).1,(ints j).2,?_⟩
  intro T hT
  rw [torsion T N hT j, image]

end Q484.AddGauss
