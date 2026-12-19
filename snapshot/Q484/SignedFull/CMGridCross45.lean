import Q484.Signed.CMActualFibre
import Q484.Signed.SigmaEllipticValues

namespace Q484.Signed
open Filter Topology PowerSeries Q484.Crystal

theorem cmGridCross45 {K : Type} [NormedField K] [CharZero K]
    [IsUltrametricDist K] [CompleteSpace K] (p : ℕ) [Fact p.Prime] [NormedAlgebra ℚ_[p] K]
    {E : WeierstrassCurve K} {v : PowerSeries K} (d : SigmaFormalChart E v) :
    ∀ᶠ z : K in 𝓝 0, z ≠ 0 → ∀ P, d.atPoint z P → ‖cmFibreS E P‖ = ‖z‖ := by
  have dw := sigma_chart_derivative_w E d.t d.w d.zero_t d.zero_w d.equation d.tangent
  obtain ⟨A,B,hA,hB,h⟩ := sigma_ode_radius p E.a₂ E.a₄ E.a₆ d.t d.w d.zero_t d.zero_w d.tangent dw
  have ht : coeff 1 d.t = 1 := by
    have e := congrArg (coeff 0) d.tangent
    rw [coeff_derivative] at e
    simpa [coeff_zero_eq_constantCoeff,d.zero_t,d.zero_w] using e
  have hw : coeff 1 d.w = 0 := by
    have e := congrArg (coeff 0) dw
    rw [coeff_derivative] at e
    simpa [coeff_zero_eq_constantCoeff,d.zero_t,d.zero_w] using e
  let c := E.a₂ / 3
  let f := fun n => coeff n d.t + c * coeff n d.w
  have bd (n : ℕ) : ‖f n‖ ≤ (A + ‖c‖ * A) * B^n := by
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul,add_mul,mul_assoc]
    exact add_le_add (h n).1 (mul_le_mul_of_nonneg_left (h n).2 (norm_nonneg _))
  obtain ⟨r,hr,near⟩ := sigma_linear_radius hB (by positivity : 0 < A + ‖c‖ * A) bd
    (by simp [f,coeff_zero_eq_constantCoeff,d.zero_t,d.zero_w]) (by simp [f,ht,hw])
  filter_upwards [Metric.ball_mem_nhds (0 : K) hr] with z hz
  intro nz P hp
  obtain ⟨a,b,ha,hb,nb,hs,rfl⟩ := hp
  have sum : HasSum (fun n => f n * z^n) (a + c*b) := by
    simpa only [f,add_mul,mul_assoc] using ha.1.add (hb.1.mul_left c)
  have bound := (near z nz (by simpa [Metric.mem_ball] using hz)).2 _ sum
  have hf : f 1 = 1 := by simp [f,ht,hw]
  rw [hf,one_mul] at bound
  change ‖-(a/b + c) / (-1/b)‖ = ‖z‖
  have e : -(a/b + c) / (-1/b) = a+c*b := by field_simp
  rw [e]
  apply le_antisymm
  · calc
      ‖a+c*b‖ = ‖(a+c*b-z)+z‖ := by rw [sub_add_cancel]
      _ ≤ max ‖a+c*b-z‖ ‖z‖ := IsUltrametricDist.norm_add_le_max _ _
      _ ≤ ‖z‖ := max_le bound.le le_rfl
  · by_contra! hlt
    have bad : ‖z‖ < ‖z‖ := calc
      ‖z‖ = ‖-(a+c*b-z)+(a+c*b)‖ := by congr 1; ring
      _ ≤ max ‖-(a+c*b-z)‖ ‖a+c*b‖ := IsUltrametricDist.norm_add_le_max _ _
      _ < ‖z‖ := max_lt (by rw [norm_neg]; exact bound) hlt
    exact (lt_irrefl _) bad

theorem cmGridCrossFamily45 {K : Type} [NormedField K] [DecidableEq K] [CharZero K]
    [IsUltrametricDist K] [CompleteSpace K] (p : ℕ) [Fact p.Prime] [NormedAlgebra ℚ_[p] K]
    {E : WeierstrassCurve K} {v : PowerSeries K} (d : SigmaFormalChart E v)
    {I : Type*} [Finite I] (q : I → K) :
    ∀ᶠ z : K in 𝓝 0, ∀ i j, z * (q i + q j) ≠ 0 →
      ∀ A B : E.toAffine.Point, d.atPoint (z * (q i + q j)) (A + B) →
        ‖cmFibreS E (A+B) / (z*q i + z*q j)‖ = 1 := by
  refine eventually_all.mpr fun i => eventually_all.mpr fun j => ?_
  have small : Tendsto (fun z : K => z * (q i + q j)) (𝓝 0) (𝓝 0) := by
    simpa only [id_eq,zero_mul] using
      ((continuous_id.continuousAt (x := (0 : K))).tendsto.mul_const (q i + q j))
  filter_upwards [small.eventually (cmGridCross45 p d)] with z h
  intro hn A B point
  rw [← mul_add, norm_div, h hn _ point, div_self (norm_ne_zero_iff.mpr hn)]

#print axioms cmGridCross45
#print axioms cmGridCrossFamily45
end Q484.Signed