import Mathlib
namespace Q484.Native1421
open MvPolynomial
theorem unscaleMarked {F T ι : Type*} [Field F] [Field T] [Algebra F T]
    (x : ι → T) (c : ι → F) (hc : ∀ i, c i ≠ 0)
    (h : AlgebraicIndependent F (fun i => algebraMap F T (c i) * x i)) :
    AlgebraicIndependent F x := by
  classical
  let σ : MvPolynomial ι F →ₐ[F] MvPolynomial ι F :=
    aeval (fun i => C (c i) * X i)
  let τ : MvPolynomial ι F →ₐ[F] MvPolynomial ι F :=
    aeval (fun i => C ((c i)⁻¹) * X i)
  have hστ : σ.comp τ = AlgHom.id F (MvPolynomial ι F) := by
    ext i : 1
    have hi : (C ((c i)⁻¹) : MvPolynomial ι F) * C (c i) = 1 := by
      rw [← map_mul, inv_mul_cancel₀ (hc i), map_one]
    simp only [AlgHom.comp_apply, AlgHom.id_apply, σ, τ, aeval_X, map_mul, aeval_C]
    change C ((c i)⁻¹) * (C (c i) * X i) = X i
    rw [← mul_assoc, hi, one_mul]
  have he : (aeval (R := F) (fun i => algebraMap F T (c i) * x i)).comp τ =
      aeval (R := F) x := by
    ext i : 1
    simp only [AlgHom.comp_apply, τ, aeval_X, map_mul, aeval_C]
    rw [← mul_assoc, ← map_mul, inv_mul_cancel₀ (hc i), map_one, one_mul]
  intro f g hfg
  have ht : τ f = τ g := by
    apply h
    change ((aeval (R := F) (fun i => algebraMap F T (c i) * x i)).comp τ) f =
      ((aeval (R := F) (fun i => algebraMap F T (c i) * x i)).comp τ) g
    rw [he]
    exact hfg
  have hs := congrArg σ ht
  change (σ.comp τ) f = (σ.comp τ) g at hs
  rw [hστ] at hs
  exact hs

theorem unscaleMarkedBlocks {F T I J : Type*} [Field F] [Field T] [Algebra F T]
    (q t : I → T) (g : J → T) (m : F) (hm : m ≠ 0)
    (h : AlgebraicIndependent F
      (Sum.elim (Sum.elim (fun i => algebraMap F T m * q i) t)
        (fun z => algebraMap F T (m ^ 2) * g z))) :
    AlgebraicIndependent F (Sum.elim (Sum.elim q t) g) := by
  apply unscaleMarked (Sum.elim (Sum.elim q t) g)
    (Sum.elim (Sum.elim (fun _ => m) (fun _ => 1)) (fun _ => m ^ 2))
  · rintro ((i | j) | k) <;> simp [hm]
  · convert h using 1
    funext z
    rcases z with (i | j) | k <;> simp
end Q484.Native1421
