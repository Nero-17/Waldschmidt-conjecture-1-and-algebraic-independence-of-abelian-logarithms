import Mathlib

namespace Q484.CrystalFull
open WeierstrassCurve
variable {R F K : Type*} [CommRing R] [Field F] [CharZero F] [Field K] [CharZero K]

set_option maxHeartbeats 1800000 in
theorem jetModel_discriminant (J : WeierstrassCurve R) :
    J.c₄^3-J.c₆^2 = 1728*J.Δ := by
  simp only [WeierstrassCurve.c₄,WeierstrassCurve.c₆,WeierstrassCurve.Δ,
    WeierstrassCurve.b₂,WeierstrassCurve.b₄,WeierstrassCurve.b₆,WeierstrassCurve.b₈]
  ring

theorem jetModel_unit (J : WeierstrassCurve (Polynomial R))
    [(J.map (Polynomial.evalRingHom 0)).IsElliptic] : IsUnit (J.Δ.eval 0) := by
  have h := (J.map (Polynomial.evalRingHom 0)).isUnit_Δ
  rw [map_Δ] at h
  exact h

theorem jetModelInvariant_of_map (J : WeierstrassCurve (Polynomial R))
    (i : R →+* K) (φ : F →+* K) (A B : Polynomial F) (hΔ : IsUnit (J.Δ.eval 0))
    (h₄ : Polynomial.C (12:K) * A.map φ = J.c₄.map i)
    (h₆ : Polynomial.C (216:K) * B.map φ = J.c₆.map i) :
    (A^3-27*B^2).eval 0 ≠ 0 ∧ (A^3-27*B^2).map φ = J.Δ.map i := by
  have e := congrArg (Polynomial.mapRingHom i) (jetModel_discriminant J)
  rw [map_sub,map_pow,map_pow,map_mul,map_ofNat] at e
  change (J.c₄.map i)^3-(J.c₆.map i)^2 = 1728*J.Δ.map i at e
  rw [← h₄,← h₆,map_ofNat,map_ofNat] at e
  have he : (A^3-27*B^2).map φ = J.Δ.map i := by
    apply mul_left_cancel₀ (show (1728 : Polynomial K) ≠ 0 by norm_num)
    rw [Polynomial.map_sub,Polynomial.map_pow,Polynomial.map_mul,
      Polynomial.map_ofNat,Polynomial.map_pow]
    linear_combination e
  refine ⟨?_,he⟩
  have h₀ : (J.Δ.map i).eval 0 = i (J.Δ.eval 0) := by
    rw [← map_zero i,Polynomial.eval_map_apply]
  have h₁ : ((A^3-27*B^2).map φ).eval 0 = φ ((A^3-27*B^2).eval 0) := by
    rw [← map_zero φ,Polynomial.eval_map_apply]
  rw [he,h₀] at h₁
  exact (map_ne_zero φ).mp (h₁ ▸ (hΔ.map i).ne_zero)

noncomputable def jetModelA (J : WeierstrassCurve (Polynomial R)) (j : R →+* F) :=
  J.c₄.map j * Polynomial.C (12:F)⁻¹

noncomputable def jetModelB (J : WeierstrassCurve (Polynomial R)) (j : R →+* F) :=
  J.c₆.map j * Polynomial.C (216:F)⁻¹

theorem jetModelInvariant (J : WeierstrassCurve (Polynomial R))
    [(J.map (Polynomial.evalRingHom 0)).IsElliptic] (j : R →+* F) (φ : F →+* K) :
    let A := jetModelA J j
    let B := jetModelB J j
    let i := φ.comp j
    (A^3-27*B^2).eval 0 ≠ 0 ∧ IsUnit (J.Δ.eval 0) ∧
      (A^3-27*B^2).map φ = J.Δ.map i ∧
      Polynomial.C (12:K) * A.map φ = J.c₄.map i ∧
      Polynomial.C (216:K) * B.map φ = J.c₆.map i := by
  have h₄ : Polynomial.C (12:K) * (jetModelA J j).map φ = J.c₄.map (φ.comp j) := by
    rw [jetModelA,Polynomial.map_mul,Polynomial.map_map,Polynomial.map_C,map_inv₀,
      map_ofNat φ,mul_left_comm,← map_mul,mul_inv_cancel₀ (by norm_num),map_one,mul_one]
  have h₆ : Polynomial.C (216:K) * (jetModelB J j).map φ = J.c₆.map (φ.comp j) := by
    rw [jetModelB,Polynomial.map_mul,Polynomial.map_map,Polynomial.map_C,map_inv₀,
      map_ofNat φ,mul_left_comm,← map_mul,mul_inv_cancel₀ (by norm_num),map_one,mul_one]
  have hΔ := jetModel_unit J
  obtain ⟨h,he⟩ := jetModelInvariant_of_map J (φ.comp j) φ _ _ hΔ h₄ h₆
  exact ⟨h,hΔ,he,h₄,h₆⟩

end Q484.CrystalFull
