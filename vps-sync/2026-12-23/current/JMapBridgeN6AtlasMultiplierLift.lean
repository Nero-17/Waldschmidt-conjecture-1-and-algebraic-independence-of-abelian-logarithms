import JMapBridgeN6FrameLocalizationIdentity

namespace Q484.PackSeven

/-- N6Kodaira (TeX 854): supply the actual chart family, separation and
closure of the core under the partition multipliers. Use the resulting L
and act together in n6AtlasAdjoint at the adjoint step of n6CreationJet.
The partition identity, support and integral formulas still have to be
proved for those geometric data. -/
theorem n6AtlasMultiplierLift {α E V : Type*} [AddCommGroup E] [Module ℝ E]
    (F : α → E →ₗ[ℝ] (V → ℂ)) (Ω : α → Set V)
    (sep : ∀ u, (∀ k x, x ∈ Ω k → F k u x = 0) → u = 0)
    (χ : α → α → V → ℝ)
    (closedMul : ∀ l u, ∃ v, ∀ k x, x ∈ Ω k →
      F k v x = (χ k l x : ℂ) * F k u x) :
    ∃ L : α → E →ₗ[ℝ] E, ∀ k l u x, x ∈ Ω k →
      F k (L l u) x = (χ k l x : ℂ) * F k u x := by
  choose T hT using closedMul
  have ha (l : α) (u v : E) : T l (u + v) = T l u + T l v := by
    apply n6FrameEqOfLocalEq F Ω sep
    intro k x hx
    rw [hT l (u + v) k x hx, map_add, Pi.add_apply, map_add, Pi.add_apply,
      hT l u k x hx, hT l v k x hx, mul_add]
  have hs (l : α) (r : ℝ) (u : E) : T l (r • u) = r • T l u := by
    apply n6FrameEqOfLocalEq F Ω sep
    intro k x hx
    rw [hT l (r • u) k x hx, map_smul, Pi.smul_apply, map_smul, Pi.smul_apply,
      hT l u k x hx, mul_smul_comm]
  let L : α → E →ₗ[ℝ] E := fun l =>
    { toFun := T l
      map_add' := ha l
      map_smul' := hs l }
  exact ⟨L, fun k l u x hx => hT l u k x hx⟩

#print axioms n6AtlasMultiplierLift
end Q484.PackSeven
