import Q484.CrystalFull.JetModelInvariant

namespace Q484.CrystalFull
open WeierstrassCurve
variable {R F K : Type*} [CommRing R] [Field F] [CharZero F] [Field K] [CharZero K]

theorem jetModelInvariant_long (φ : F →+* K) (i : R →+* K)
    (J : WeierstrassCurve (Polynomial R)) (W : WeierstrassCurve (Polynomial F))
    [(J.map (Polynomial.evalRingHom 0)).IsElliptic]
    (h₁ : W.a₁.map φ = J.a₁.map i) (h₂ : W.a₂.map φ = J.a₂.map i)
    (h₃ : W.a₃.map φ = J.a₃.map i) (h₄ : W.a₄.map φ = J.a₄.map i)
    (h₆ : W.a₆.map φ = J.a₆.map i) :
    let A := W.c₄ * Polynomial.C (12:F)⁻¹
    let B := W.c₆ * Polynomial.C (216:F)⁻¹
    (A^3-27*B^2).eval 0 ≠ 0 ∧ IsUnit (J.Δ.eval 0) ∧
      (A^3-27*B^2).map φ = J.Δ.map i ∧
      Polynomial.C (12:K) * A.map φ = J.c₄.map i ∧
      Polynomial.C (216:K) * B.map φ = J.c₆.map i := by
  have e : W.map (Polynomial.mapRingHom φ) = J.map (Polynomial.mapRingHom i) := by
    ext1
    · exact h₁
    · exact h₂
    · exact h₃
    · exact h₄
    · exact h₆
  have ec₄ := congrArg WeierstrassCurve.c₄ e
  have ec₆ := congrArg WeierstrassCurve.c₆ e
  rw [map_c₄,map_c₄] at ec₄
  rw [map_c₆,map_c₆] at ec₆
  have hc₄ : Polynomial.C (12:K) * (W.c₄ * Polynomial.C (12:F)⁻¹).map φ = J.c₄.map i := by
    rw [Polynomial.map_mul,Polynomial.map_C,map_inv₀,map_ofNat φ,mul_left_comm,
      ← map_mul,mul_inv_cancel₀ (by norm_num),map_one,mul_one]
    exact ec₄
  have hc₆ : Polynomial.C (216:K) * (W.c₆ * Polynomial.C (216:F)⁻¹).map φ = J.c₆.map i := by
    rw [Polynomial.map_mul,Polynomial.map_C,map_inv₀,map_ofNat φ,mul_left_comm,
      ← map_mul,mul_inv_cancel₀ (by norm_num),map_one,mul_one]
    exact ec₆
  have hΔ := jetModel_unit J
  obtain ⟨h,he⟩ := jetModelInvariant_of_map J i φ _ _ hΔ hc₄ hc₆
  exact ⟨h,hΔ,he,hc₄,hc₆⟩

end Q484.CrystalFull
