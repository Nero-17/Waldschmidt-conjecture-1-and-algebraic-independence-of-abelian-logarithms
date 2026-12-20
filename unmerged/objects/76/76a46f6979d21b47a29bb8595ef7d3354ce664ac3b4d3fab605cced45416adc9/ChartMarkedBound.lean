import Q484.HeightComplex.ChartEllipticBound
namespace Q484.Height.MarkedProjection
open Q484.Scales Filter
variable {I : Type} {K : I → Type} {d : ℕ}
set_option maxHeartbeats 2400000

theorem FrameForms.markBound (A : FrameForms K d) (E : EllipticChart K) (i : I) (j : K i)
    (add : ∀ z, E.S z ≠ 0 → (E.X z - E.X (E.q i j)) * (E.S z * E.S (E.q i j))^2 =
      -(E.S (z + E.q i j) * E.S (z - E.q i j))) :
    ∀ᶠ m : ℕ in atTop, ∀ p, ‖p‖ ≤ 2 →
    let z := A.z i p
    let q := E.q i j
    (∀ a ∈ ({z,z+q,z-q} : Set ℂ), E.S a ≠ 0 ∧ ‖(E.S a)⁻¹‖ ≤ smoothR m ^ 51) →
    E.X z - E.X q ≠ 0 ∧ ‖(E.X z - E.X q)⁻¹‖ ≤ smoothR m ^ 154 ∧
    ‖(A.values E p).Y i j‖ ≤ smoothR m ^ 154 ∧ ‖((A.values E p).Y i j)⁻¹‖ ≤ smoothR m ^ 154 := by
  let q := E.q i j
  let f := fun p => Complex.exp (A.γ i j p) * E.s i j * Complex.exp (-(A.t i p * q))
  have hf : Continuous f := by
    exact (((A.γ i j).continuous_of_finiteDimensional.cexp.mul continuous_const).mul
      (((A.t i).continuous_of_finiteDimensional.mul continuous_const).neg.cexp))
  have hn (p) : f p ≠ 0 := mul_ne_zero (mul_ne_zero (Complex.exp_ne_zero _) (E.hs i j))
    (Complex.exp_ne_zero _)
  have hz := (A.z i).continuous_of_finiteDimensional
  have hu : Continuous (fun p => E.S (A.z i p) * E.S q) :=
    (E.hd.continuous.comp hz).mul continuous_const
  have hb : Continuous (fun p => f p * E.S (A.z i p + q) / E.S q) :=
    (hf.mul (E.hd.continuous.comp (hz.add continuous_const))).div_const _
  have hc : Continuous (fun p => E.S (A.z i p) * E.S q / f p) := hu.div hf hn
  filter_upwards [chartCompact _ ((hu.pow 2).neg),chartCompact _ hb,chartCompact _ hc,
    smooth_top.eventually (eventually_ge_atTop 1)] with m hU hB hC hr
  intro p hp z q' h
  obtain ⟨h₀,b₀⟩ := h z (by simp)
  obtain ⟨h₁,b₁⟩ := h (z+q) (by simp [q',q])
  obtain ⟨h₂,b₂⟩ := h (z-q) (by simp [q',q])
  have ho : ‖(1 : ℂ)‖ ≤ smoothR m ^ 51 := by rw [norm_one]; exact one_le_pow₀ hr
  have hx : E.X z - E.X q ≠ 0 := left_ne_zero_of_mul
    ((add z h₀).symm ▸ neg_ne_zero.mpr (mul_ne_zero h₁ h₂) :
      (E.X z - E.X q) * (E.S z * E.S q)^2 ≠ 0)
  have hq : E.S q ≠ 0 := E.hq i j
  have hy : (A.values E p).Y i j = f p * E.S (z+q) / (E.S z * E.S q) := by
    unfold FrameForms.values EllipticChart.values f
    dsimp only [z,q]
    ring
  refine ⟨hx,?_,?_,?_⟩
  · have he : (E.X z - E.X q)⁻¹ =
        -((E.S z * E.S q)^2) * (E.S (z+q))⁻¹ * (E.S (z-q))⁻¹ := by
      field_simp
      linear_combination add z h₀
    rw [he]
    simpa only [mul_one,Pi.neg_apply,Pi.pow_apply] using chartProduct hr (hU p hp) b₁ b₂ ho
  · rw [hy, mul_comm (E.S z), ← div_div, div_eq_mul_inv _ (E.S z)]
    simpa only [mul_one] using chartProduct hr (hB p hp) b₀ ho ho
  · rw [hy,inv_div,← div_div, div_eq_mul_inv _ (E.S (z+q))]
    simpa only [mul_one] using chartProduct hr (hC p hp) b₁ ho ho
end Q484.Height.MarkedProjection

