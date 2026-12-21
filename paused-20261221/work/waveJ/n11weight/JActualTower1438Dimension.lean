import Q484.Curve.TraceRank
import JActualTower1438Kummer
namespace Q484.Curve
open Module Function WeierstrassCurve.Affine

theorem tower1438TraceDimension {K U L D : Type*} [Field K] [CharZero K] [DecidableEq K]
    (G : Submodule (ZMod 2) (ModTwo (descentCurve K).Point))
    (S : Submodule (ZMod 2) (UnitClasses K)) [FiniteDimensional (ZMod 2) S]
    [AddCommGroup U] [Module (ZMod 2) U]
    [AddCommGroup L] [Module (ZMod 2) L] [FiniteDimensional (ZMod 2) L]
    [AddCommGroup D] [Module (ZMod 2) D] [FiniteDimensional (ZMod 2) D]
    (norm : S →ₗ[ZMod 2] U) (htotal : finrank (ZMod 2) S ≤ 4)
    (rational : (ZMod 2 × ZMod 2) →ₗ[ZMod 2] S)
    (detect : ∀ x, norm (rational x) = 0 → x = 0)
    (h₁ : ∀ x : G, kummerFirstModTwo K x.val ∈ S)
    (h₂ : ∀ x : G, kummerSecondModTwo K x.val ∈ S)
    (n₁ : ∀ x : G, norm ⟨kummerFirstModTwo K x.val, h₁ x⟩ = 0)
    (n₂ : ∀ x : G, norm ⟨kummerSecondModTwo K x.val, h₂ x⟩ = 0) :
    let first := tower1438Coordinate G S norm (kummerFirstModTwo K) h₁ n₁
    let second := tower1438Coordinate G S norm (kummerSecondModTwo K) h₂ n₂
    ∀ (points : D →ₗ[ZMod 2] G)
    (atTwo : G →ₗ[ZMod 2] L) (loc : LinearMap.ker norm →ₗ[ZMod 2] U)
    (fstLocal sndLocal : L →ₗ[ZMod 2] U)
    (hd : finrank (ZMod 2) D = 2)
    (hind : Injective (loc.comp (first.comp points)))
    (hf : ∀ x, fstLocal (atTwo x) = loc (first x))
    (hs : ∀ x, sndLocal (atTwo x) = loc (second x))
    (dim : finrank (ZMod 2) L = 4) (T : L →ₗ[ZMod 2] L)
    (trace : ∀ x, x + T x + T (T x) + T (T (T x)) + T (T (T (T x))) = 0)
    (action : U →ₗ[ZMod 2] U) (equiv : ∀ x, fstLocal (T x) = action (fstLocal x)),
    finrank (ZMod 2) G = 2 := by
  intro first second points atTwo loc fstLocal sndLocal hd hind hf hs dim T trace action equiv
  have hp : Injective (first.prod second) := tower1438Kummer G S norm h₁ h₂ n₁ n₂
  letI : FiniteDimensional (ZMod 2) G := FiniteDimensional.of_injective (first.prod second) hp
  have hinj : Injective (norm.rangeRestrict.comp rational) := by
    intro x y h
    apply sub_eq_zero.mp
    apply detect
    rw [map_sub, map_sub, sub_eq_zero]
    exact congrArg Subtype.val h
  have hr : 2 ≤ finrank (ZMod 2) (LinearMap.range norm) := by
    simpa [Module.finrank_prod] using LinearMap.finrank_le_finrank_of_injective hinj
  exact traceRankTwo norm htotal hr points first second atTwo loc fstLocal sndLocal
    hd hind hp hf hs dim T trace action equiv

#print axioms tower1438TraceDimension
end Q484.Curve
