import Q484.HeightFull.VectorDiskCoordinate
namespace Q484.HeightDisk
open PowerSeries WeierstrassCurve.Affine
open scoped Classical
variable {K I : Type} [NontriviallyNormedField K] [CharZero K] [IsUltrametricDist K] [CompleteSpace K]
set_option maxHeartbeats 2000000

theorem vectorDiskExtract (p : ℕ) [hp : Fact p.Prime] [NormedAlgebra ℚ_[p] K]
    (E : WeierstrassCurve K) [E.IsElliptic]
    (h1 : ‖E.a₁‖ ≤ 1) (h2 : ‖E.a₂‖ ≤ 1) (h3 : ‖E.a₃‖ ≤ 1)
    (h4 : ‖E.a₄‖ ≤ 1) (h6 : ‖E.a₆‖ ≤ 1)
    (Y Z : I → E.toAffine.Point) (b : I → K)
    (hy : ∀ i, ∃ (x y : K) (h : E.toAffine.Nonsingular x y),
      Y i = .some x y h ∧ ‖x‖ < (p:ℝ)^12)
    (hz : ∀ i, (Z i = 0 ∧ ‖b i‖ ≤ ((p:ℝ)^6)⁻¹) ∨
      ∃ (x y : K) (h : E.toAffine.Nonsingular x y),
        Z i = .some x y h ∧ (p:ℝ)^20 ≤ ‖x‖ ∧ ‖b i - y/x - E.a₁/2‖ ≤ ((p:ℝ)^6)⁻¹) :
    ∃ W T : PowerSeries K, LongWEquation E W ∧
      derivative (X*T) = PowerSeries.subst (X*T) (longField E W) ∧
      ∃ H : AddSubgroup E.toAffine.Point, ∃ φ : parameterDisk p K ≃+ H,
        (∀ q : parameterDisk p K, (φ q).val = longGroupPoint E W T q.val) ∧
        ∃ δ : I → parameterDisk p K, (∀ i, Z i = (φ (δ i)).val) ∧
          (∀ i, Y i ∉ H) ∧ (∀ i, ‖b i + longL E W T (δ i).val‖ ≤ ((p:ℝ)^6)⁻¹) := by
  obtain ⟨W,T,hw,hflow,H,φ,agree,mem⟩ := longGroupEquiv p E h1 h2 h3 h4 h6
  have hp1 : 1 < (p:ℝ) := by exact_mod_cast hp.out.one_lt
  have small (i : I) : ∃ q : parameterDisk p K, Z i = (φ q).val ∧
      ‖b i + longL E W T q.val‖ ≤ ((p:ℝ)^6)⁻¹ := by
    rcases hz i with ⟨zero,hb⟩|⟨x,y,h,ez,hx,hb⟩
    · refine ⟨0,by rw [map_zero]; exact zero,?_⟩
      rw [AddSubgroup.coe_zero,zetaZero E W T hw hflow,add_zero]
      exact hb
    have eq := equation_iff_nonsingular.mpr h
    rw [equation_iff] at eq
    have he : y^2 + E.a₁*x*y + E.a₃*y = x^3 + E.a₂*x^2 + E.a₄*x + E.a₆ := by
      linear_combination eq
    have hx' : (p:ℝ)^12 ≤ ‖x‖ :=
      (pow_le_pow_right₀ hp1.le (by decide : 12 ≤ 20)).trans hx
    obtain ⟨q,⟨hq,hn,rfl,rfl⟩,_⟩ :=
      (longPointRange p E W T h1 h2 h3 h4 h6 hw hflow x y).mp ⟨he,hx'⟩
    refine ⟨⟨q,hq⟩,?_,?_⟩
    · rw [ez,agree]
      exact (longGroupPoint_some E W T q hn (equation_iff_nonsingular.mpr h)).symm
    have deep : ‖q‖ ≤ ((p:ℝ)^10)⁻¹ := by
      have nq := norm_pos_iff.mpr hn
      rw [(longPoint p E W T h1 h2 h3 h4 h6 hw hflow q hq hn).2.1,
        ← inv_inv ((p:ℝ)^20),inv_le_inv₀ (by positivity) (by positivity),
        show (p:ℝ)^20 = ((p:ℝ)^10)^2 by ring,← inv_pow] at hx
      exact le_of_sq_le_sq hx (by positivity)
    exact vectorDiskCoordinate p E W T h1 h2 h3 h4 h6 hw hflow q hq hn deep (b i) hb
  choose δ hr bound using small
  refine ⟨W,T,hw,hflow,H,φ,agree,δ,hr,?_,bound⟩
  intro i hi
  obtain ⟨x,y,h,ey,hx⟩ := hy i
  rcases (mem _).mp hi with h0|⟨u,v,k,eu,hu⟩
  · rw [ey] at h0
    cases h0
  · have e := (Point.some.inj (ey.symm.trans eu)).1
    exact hx.not_ge (e.symm ▸ hu)
#print axioms vectorDiskExtract
end Q484.HeightDisk
