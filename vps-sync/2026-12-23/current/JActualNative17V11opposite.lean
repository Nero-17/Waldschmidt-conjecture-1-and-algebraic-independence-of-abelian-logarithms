import Q484.HeightGrid.HValueUnit
namespace Q484.Native1421
open Q484.HeightGrid PowerSeries Filter Topology

theorem hpOpposite_rigid {K G I : Type} [NormedField K] [CompleteSpace K]
    [AddCommGroup G] {F : Filter I} [F.NeBot]
    (P : G → PowerSeries K) (T : G) (q s Xq XT : K)
    (hP : ∀ t, constantCoeff (P t) = 1)
    {B : ℝ} (hb : 0 ≤ B) (hq : B * ‖q‖ < 1)
    (h : ∀ t n, ‖(P t).coeff n‖ ≤ B^n ∧ ‖((P t)⁻¹).coeff n‖ ≤ B^n)
    (hid : hValue (P T) q * hValue (P (-T)) q = s^2 * (Xq-XT))
    (frame : I → K) (out : K)
    (hframe : Tendsto frame F (𝓝 ((s^2 * (Xq-XT))⁻¹)))
    (hout : Tendsto (fun i => (hValue (P T) q * hValue (P (-T)) q) * frame i) F (𝓝 out)) :
    s ≠ 0 ∧ Xq ≠ XT ∧ out = 1 ∧
    (T = -T → (hValue (P T) q)^2 * (s^2 * (Xq-XT))⁻¹ = 1) := by
  have ha := (hValue_unit (hP T) (h T) hb hq).1
  have hc := (hValue_unit (hP (-T)) (h (-T)) hb hq).1
  have hn : s^2 * (Xq-XT) ≠ 0 := hid ▸ mul_ne_zero ha hc
  have hs : s ≠ 0 := by
    intro hz
    simp [hz] at hn
  have hx : Xq ≠ XT := sub_ne_zero.mp (right_ne_zero_of_mul hn)
  have he : hValue (P T) q * hValue (P (-T)) q * (s^2 * (Xq-XT))⁻¹ = 1 := by
    rw [hid,mul_inv_cancel₀ hn]
  have ht : Tendsto (fun i => (hValue (P T) q * hValue (P (-T)) q) * frame i)
      F (𝓝 (hValue (P T) q * hValue (P (-T)) q * (s^2 * (Xq-XT))⁻¹)) :=
    tendsto_const_nhds.mul hframe
  refine ⟨hs,hx,(tendsto_nhds_unique hout ht).trans he,?_⟩
  intro htors
  rw [← htors] at he
  rw [pow_two]
  exact he

#print axioms hpOpposite_rigid
end Q484.Native1421
