import Q484.SignedFull.KatoPointAction30

namespace Q484.Signed
open WeierstrassCurve.Affine Filter Topology
local notation "Ω" => AlgebraicClosure ℚ
local notation "Γ₀" => (Ω ≃ₐ[ℚ] Ω)

private theorem katoPointFix30 (x : Ω) :
    ∀ᶠ g : Γ₀ in 𝓝 1, g x = x := by
  apply (krullTopology_mem_nhds_one_iff ℚ Ω {g : Γ₀ | g x = x}).mpr
  refine ⟨IntermediateField.adjoin ℚ ({x} : Set Ω),
    IntermediateField.adjoin.finiteDimensional (Algebra.IsIntegral.isIntegral x), ?_⟩
  intro g hg
  change g ∈ (IntermediateField.adjoin ℚ ({x} : Set Ω)).fixingSubgroup at hg
  rw [IntermediateField.mem_fixingSubgroup_iff] at hg
  exact hg x (IntermediateField.subset_adjoin ℚ _ (Set.mem_singleton x))

theorem katoPointContinuous30 (W : WeierstrassCurve.Affine ℚ) [DecidableEq Ω]
    [TopologicalSpace (Point (W.baseChange Ω))] [DiscreteTopology (Point (W.baseChange Ω))] :
    letI := katoPointAction30 W
    ContinuousSMul Γ₀ (Point (W.baseChange Ω)) := by
  letI := katoPointAction30 W
  have fixed (P : Point (W.baseChange Ω)) : ∀ᶠ g : Γ₀ in 𝓝 1, g • P = P := by
    cases P with
    | zero => exact Eventually.of_forall fun g => smul_zero g
    | some x y h =>
      filter_upwards [katoPointFix30 x, katoPointFix30 y] with g hx hy
      change Point.some (g.toAlgHom x) (g.toAlgHom y)
        ((W.baseChange_nonsingular g.toAlgHom.injective x y).mpr h) = Point.some x y h
      rw [Point.some.injEq]
      exact ⟨hx, hy⟩
  constructor
  apply continuous_iff_continuousAt.mpr
  rintro ⟨g,P⟩
  have ht : Tendsto (fun z : Γ₀ × Point (W.baseChange Ω) => g⁻¹ * z.1)
      (𝓝 (g,P)) (𝓝 1) := by
    rw [← inv_mul_cancel g]
    exact
      ((continuous_const.mul continuous_fst :
        Continuous (fun z : Γ₀ × Point (W.baseChange Ω) => g⁻¹ * z.1)).tendsto (g,P))
  have hp : ∀ᶠ z : Γ₀ × Point (W.baseChange Ω) in 𝓝 (g,P), z.2 = P :=
    (continuous_snd.tendsto (g,P)).eventually (p := fun y => y = P)
      (by rw [nhds_discrete]; exact eventually_pure.mpr rfl)
  apply tendsto_const_nhds.congr'
  filter_upwards [ht.eventually (fixed P), hp] with z hz he
  change g • P = z.1 • z.2
  rw [he]
  simpa only [← mul_smul, mul_inv_cancel_left] using
    (congrArg (fun Q => g • Q) hz).symm

#print axioms katoPointContinuous30
end Q484.Signed
