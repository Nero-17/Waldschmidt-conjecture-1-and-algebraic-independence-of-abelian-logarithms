import Q484.MixedSlots.ThreeGridDescentN6

namespace Q484.MixedSlots
open Q484.Height Q484.JointCrystal Q484.Crystal Q484.ChartPhysical WeierstrassCurve.Affine
attribute [local instance] weierstrassAction

set_option maxHeartbeats 1500000 in
theorem threeShiftLedgerBareXYN7 {K M L : Type} [Field K] [Field M] [Field L]
    [Algebra K M] [Algebra K L] [Algebra M L] [IsScalarTower K M L]
    [Algebra K ℂ] [DecidableEq L]
    (E : WeierstrassCurve.Affine K) (σ : M →ₐ[K] ℂ)
    (γ : M ≃ₐ[K] M) (g : L ≃ₐ[K] L)
    (lift : ∀ x, algebraMap M L (γ x) = g (algebraMap M L x))
    (P R : Point (E.baseChange L)) (move : g • P = R)
    (a b : Bool → M)
    (ha : ∀ j, algebraMap M L (a j) = affineCoords _ P j)
    (hb : ∀ j, algebraMap M L (b j) = affineCoords _ R j) :
    let W := E.baseChange M
    (∀ j, γ (a j) = b j) ∧
    σ (γ (a false + W.b₂ / 12)) = σ (b false + W.b₂ / 12) ∧
    σ (γ (2 * a true + W.a₁ * a false + W.a₃)) =
      σ (2 * b true + W.a₁ * b false + W.a₃) := by
  intro W
  have xy (j : Bool) : γ (a j) = b j := by
    apply (algebraMap M L).injective
    rw [lift, ha, hb, ← move]
    cases P with
    | zero => exact map_zero g
    | some x y h => cases j <;> rfl
  have h₁ : γ W.a₁ = W.a₁ := γ.commutes E.a₁
  have h₃ : γ W.a₃ = W.a₃ := γ.commutes E.a₃
  have h₂ : γ W.b₂ = W.b₂ := by
    change γ (E.map (algebraMap K M)).b₂ = (E.map (algebraMap K M)).b₂
    rw [WeierstrassCurve.map_b₂, γ.commutes]
  refine ⟨xy, ?_, ?_⟩
  · apply congrArg σ
    rw [map_add, map_div₀, xy, h₂, map_ofNat]
  · apply congrArg σ
    rw [map_add, map_add, map_mul, map_mul, xy, xy, h₁, h₃, map_ofNat]

#print axioms threeShiftLedgerBareXYN7
end Q484.MixedSlots
