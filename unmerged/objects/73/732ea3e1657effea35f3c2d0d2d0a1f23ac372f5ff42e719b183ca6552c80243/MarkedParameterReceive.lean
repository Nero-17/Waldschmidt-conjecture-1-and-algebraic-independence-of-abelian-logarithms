import Q484.HeightFull.MarkedPhysicalReceive
import Q484.HeightFull.MarkedParameterUniform

namespace Q484.HeightFull
open Q484.Height.MarkedProjection Q484.Height.SigmaPeriods Real
open scoped Classical
set_option maxHeartbeats 1800000
variable {I L : Type} {J : I → Type} [Field L] [NumberField L]
    [Fintype I] [∀ i, Fintype (J i)]

theorem markedParameterReceive (K : Type) [NormedField K] [CharZero K]
    (u t : ∀ i, J i → L) :
    ∃ H : ℝ, 0 ≤ H ∧ ∀ (F : Type) [Field F] [Algebra L F] (τ : F →+* K)
      (W : WeierstrassCurve.Affine L) (i : I) (j : J i)
      (P : (W.baseChange F).Point), markedX P = algebraMap L F (u i j) →
      markedY P = algebraMap L F (t i j) →
      ‖τ (gridParameter W P)‖ ≤ exp H ∧ ‖(τ (gridParameter W P))⁻¹‖ ≤ exp H := by
  let f : (L →ₐ[ℚ] K) × (Σ i, J i) → ℝ := fun a =>
    let x := a.1 (-2 * u a.2.1 a.2.2 / t a.2.1 a.2.2)
    max ‖x‖ ‖x⁻¹‖
  obtain ⟨C,hC⟩ := (Set.finite_range f).bddAbove
  refine ⟨max 0 C,le_max_left _ _,?_⟩
  intro F _ _ τ W i j P hx hy
  have eq : gridParameter W P = algebraMap L F (-2 * u i j / t i j) := by
    rw [gridParameter,map_div₀,map_mul,map_neg,map_ofNat,← hx,← hy]
    cases P <;> rfl
  rw [eq]
  let σ := (τ.comp (algebraMap L F)).toRatAlgHom
  have h : f (σ,⟨i,j⟩) ≤ C := hC ⟨(σ,⟨i,j⟩),rfl⟩
  exact max_le_iff.mp (h.trans ((le_max_right 0 C).trans (by linarith [Real.add_one_le_exp (max 0 C)])))

theorem markedParameterReceiveY {F K : Type} [Field F] [Algebra L F] [NormedField K]
    (W : WeierstrassCurve.Affine L) (m N : ℕ) (Q : I → (W.baseChange F).Point)
    (P : ∀ i, J i → (W.baseChange F).Point) (B : I → F) (c : ∀ i, J i → F)
    (τ : F →+* K) (i : I) (j : J i) (D b H : ℝ) (hb : 0 < b)
    (par : ‖τ (gridParameter W (P i j))‖ ≤ exp H ∧ ‖(τ (gridParameter W (P i j)))⁻¹‖ ≤ exp H)
    (unit : ‖τ (c i j)‖ ≤ exp (66*D)*b^84 ∧ ‖(τ (c i j))⁻¹‖ ≤ exp (66*D)*b^84) :
    ‖τ ((gridPhysical W m N Q P B c).Y i j)‖ ≤ exp (H+66*D+84*log b) ∧
    ‖τ (((gridPhysical W m N Q P B c).Y i j)⁻¹)‖ ≤ exp (H+66*D+84*log b) := by
  rw [map_inv₀,exp_add,show (84:ℝ) = ↑(84:ℕ) by norm_num,exp_nat_mul,exp_log hb]
  exact markedPhysicalReceive W m N Q P B c τ i j D b H par unit

#print axioms markedParameterReceive
#print axioms markedParameterReceiveY
end Q484.HeightFull
