import JMapBridgeN6CoreGraphClosure

namespace Q484.Projection
open scoped InnerProductSpace
noncomputable section
set_option maxHeartbeats 2000000
variable {I E H U W : Type*} [Fintype I]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [NormedAddCommGroup U] [InnerProductSpace ℝ U]
    [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    (D A : I → E →ₗ[ℝ] E)
    (ιH : PiLp 2 (fun _ : I => E) →ₗᵢ[ℝ] H)
    (ιU : E →ₗᵢ[ℝ] U)
    (ιW : PiLp 2 (fun _ : I × I => E) →ₗᵢ[ℝ] W)

/- N6Kodaira, TeX 854–859. At the correction step instantiate E with
the smooth core and D,A with the derivatives and their formal adjoints.
Discharge the three isometries, commutation, adjunction, curvature and joint
graph density in the geometric model. Supply the actual cutoff p, its
derivative F, graph membership and cutoff bounds. Before invoking N6Mean
identify representatives of s and v, prove local holomorphy and compare
the local integrals to these norms. Use K₀=c and the very same M. -/
theorem n6CoreMeanCorrection [CompleteSpace H] [CompleteSpace U] [CompleteSpace W]
    (comm : ∀ i j u, D i (D j u) = D j (D i u))
    (c : ℝ) (M : ℕ) (hc : 0 < c) (hM : 0 < M)
    (adj : ∀ i (u v : E), ⟪D i u, v⟫_ℝ = ⟪u, A i v⟫_ℝ)
    (curvature : ∀ y : I → E, c * (M : ℝ) * (∑ i, ‖y i‖ ^ 2) ≤
      ∑ i, ∑ j, ⟪D j (A i (y i)) - A i (D j (y i)), y j⟫_ℝ)
    (dense : ∀ y ∈ n6GraphK D ιH ιW, ∀ z : U,
      (∀ u : E, ⟪y,n6CoreForm ιH (fun i => D i u)⟫_ℝ = ⟪z,ιU u⟫_ℝ) →
      (y,z,(0 : W)) ∈ closure (Set.range fun v : I → E =>
        (n6CoreForm ιH v,n6CoreAdj A ιU v,n6CoreAlt D ιW v))) :
    let S := n6GraphS D ιH ιU
    ∃ T : H →L[ℝ] U, T 0 = 0 ∧
      ∀ (p : U) (F : H), WithLp.toLp 2 (p,F) ∈ S →
      ∀ (A₀ B₀ G eta : ℝ),
      ‖F‖ ≤ A₀ * eta⁻¹ * (2 * eta) ^ M * G → ‖p‖ ≤ B₀ * G →
      let v := T F
      let s := p - v
      let D₁ := ‖F‖
      let V := ‖v‖
      let U₀ := ‖p‖
      WithLp.toLp 2 (v,F) ∈ S ∧ WithLp.toLp 2 (s,(0 : H)) ∈ S ∧
      ⟪v,s⟫_ℝ = 0 ∧ ‖s‖ ^ 2 + ‖v‖ ^ 2 = ‖p‖ ^ 2 ∧
      0 ≤ D₁ ∧ 0 ≤ V ∧ 0 ≤ U₀ ∧
      D₁ ≤ A₀ * eta⁻¹ * (2 * eta) ^ M * G ∧
      V ≤ (Real.sqrt (c * (M : ℝ)))⁻¹ * D₁ ∧ U₀ ≤ B₀ * G ∧
      ‖s‖ ≤ U₀ + V := by
  intro S
  obtain ⟨rangeK,_,_,_,T,hzero,estimate,solve⟩ :=
    n6CoreGraphClosure D A ιH ιU ιW comm c M hc hM adj curvature dense
  refine ⟨T,hzero,?_⟩
  intro p F hp A₀ B₀ G eta hF hcut v s D₁ V U₀
  have hK : F ∈ n6GraphK D ιH ιW := rangeK (WithLp.toLp 2 (p,F)) hp
  obtain ⟨hv,orth,minimal⟩ := solve F hK
  have hs : WithLp.toLp 2 (s,(0 : H)) ∈ S := by
    have sub := S.sub_mem hp hv
    rw [← WithLp.toLp_sub, Prod.mk_sub_mk, sub_self] at sub
    exact sub
  have sq : ‖s‖ ^ 2 + ‖v‖ ^ 2 = ‖p‖ ^ 2 :=
    (add_comm _ _).trans (minimal p hp).2.1.symm
  have pos : 0 < Real.sqrt (c * (M : ℝ)) :=
    Real.sqrt_pos.mpr (mul_pos hc (Nat.cast_pos.mpr hM))
  exact ⟨hv,hs,orth s hs,sq,norm_nonneg F,norm_nonneg v,norm_nonneg p,hF,
    (le_inv_mul_iff₀ pos).mpr (estimate F),hcut,norm_sub_le p v⟩

#print axioms n6CoreMeanCorrection
end
end Q484.Projection
