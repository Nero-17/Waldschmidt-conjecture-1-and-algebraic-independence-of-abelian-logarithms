import Q484.HeightDisk.LongGroupEquiv
import Q484.HeightFull.LongFiniteIndex

namespace Q484.HeightFull
open Q484.HeightDisk Q484.Height PowerSeries WeierstrassCurve.Affine
open scoped Classical

theorem markedOrbitLocalIndex (p : ℕ) [Fact p.Prime] (E : WeierstrassCurve ℚ_[p]) [E.IsElliptic]
    (h1 : ‖E.a₁‖ ≤ 1) (h2 : ‖E.a₂‖ ≤ 1) (h3 : ‖E.a₃‖ ≤ 1)
    (h4 : ‖E.a₄‖ ≤ 1) (h6 : ‖E.a₆‖ ≤ 1) :
    ∀ n : ℕ, 0 < n → Finite (E.toAffine.Point ⧸
      (nsmulAddMonoidHom (α:=E.toAffine.Point) n).range) := by
  intro n hn
  have hne : (n : ℚ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have hnpos : 0 < ‖(n : ℚ_[p])‖ := norm_pos_iff.mpr hne
  have hp : 0 < (p:ℝ) := by exact_mod_cast (Fact.out : p.Prime).pos
  obtain ⟨W,hw,_⟩ := longW_existsUnique E
  obtain ⟨T,hflow⟩ := formalFlowExists (longField E W)
  let f : parameterDisk p ℚ_[p] →+ E.toAffine.Point :=
    { toFun := fun q => longGroupPoint E W T q.val
      map_zero' := longGroupPoint_zero E W T
      map_add' := fun a b => longGroupAdd p E W T h1 h2 h3 h4 h6 hw hflow
        a.val b.val a.property b.property }
  refine longQuotientFinite E.toAffine _ (max ((p:ℝ)^12)
    ((((p:ℝ)^6)⁻¹ * ‖(n : ℚ_[p])‖)^2)⁻¹) (by positivity) ?_
  intro x y h hnmem
  apply le_of_not_ge
  intro hx
  apply hnmem
  obtain ⟨hx₁,hx₂⟩ := max_le_iff.mp hx
  have eq := equation_iff_nonsingular.mpr h
  rw [equation_iff] at eq
  have he : y^2 + E.a₁*x*y + E.a₃*y = x^3 + E.a₂*x^2 + E.a₄*x + E.a₆ := by
    linear_combination eq
  obtain ⟨q,⟨hq,hqn,rfl,rfl⟩,_⟩ :=
    (longPointRange p E W T h1 h2 h3 h4 h6 hw hflow x y).mp ⟨he,hx₁⟩
  have hqpos : 0 < ‖q‖ := norm_pos_iff.mpr hqn
  rw [(longPoint p E W T h1 h2 h3 h4 h6 hw hflow q hq hqn).2.1,
    inv_le_inv₀ (pow_pos (mul_pos (inv_pos.mpr (pow_pos hp 6)) hnpos) 2) (pow_pos hqpos 2)] at hx₂
  have hd : ‖q / (n : ℚ_[p])‖ ≤ ((p:ℝ)^6)⁻¹ := by
    rw [norm_div, div_le_iff₀ hnpos]
    exact le_of_sq_le_sq hx₂ (by positivity)
  let a : parameterDisk p ℚ_[p] := ⟨q / (n : ℚ_[p]), hd⟩
  refine ⟨f a, ?_⟩
  change n • f a = _
  rw [← map_nsmul]
  change longGroupPoint E W T (n • (q / (n : ℚ_[p]))) = _
  rw [nsmul_eq_mul, mul_div_cancel₀ _ hne]
  exact longGroupPoint_some E W T q hqn (equation_iff_nonsingular.mpr h)

#print axioms markedOrbitLocalIndex
end Q484.HeightFull

