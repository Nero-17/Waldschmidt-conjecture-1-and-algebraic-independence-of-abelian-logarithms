import Q484.Rank.CounterAll
import Q484.Geometry.Statement
import Mathlib.Algebra.DualNumber

namespace Q484.TenBridge
open Q484.Geometry Q484.Rank WeierstrassCurve Module
noncomputable section

/-- The integrality part of Nagell–Lutz for short integral equations. -/
def ShortNagellLutz : Prop :=
  ∀ a b : ℤ, 4*a^3 + 27*b^2 ≠ 0 →
    let W : WeierstrassCurve.Affine ℚ := ⟨0,0,0,a,b⟩
    ∀ (x y : ℚ) (h : W.Nonsingular x y) (n : ℕ), 0 < n →
      n • (Affine.Point.some x y h : W.Point) = 0 → ∃ m : ℤ, (m : ℚ) = x

theorem nagellLutz_specialize (nl : ShortNagellLutz) : CounterNagellLutz := by
  have h := nl (-25) 0 (by norm_num)
  simp only [Int.cast_neg, Int.cast_ofNat, Int.cast_zero] at h
  intro x y hs n hn hz
  apply h x y hs n.natAbs (Int.natAbs_pos.mpr hn)
  rw [← natCast_zsmul, Int.natCast_natAbs]
  rcases le_total 0 n with hp | hm
  · rwa [abs_of_nonneg hp]
  · rw [abs_of_nonpos hm, neg_zsmul, neg_eq_zero]; exact hz

/-- The Y = 1 chart around [0:1:0] has equation w = t³ - tw².
The external chart identification gives the two infinitesimal coordinates
and their joint range, with no dimension specified. -/
theorem cubic_tangent_dimension (E : AbelianVariety ℚ)
    (coordinates : lieSpace E.variety E.origin →ₗ[ℚ] ℚ × ℚ)
    (faithful : Function.Injective coordinates)
    (chart : ∀ a b : ℚ, (a,b) ∈ LinearMap.range coordinates ↔
      (⟨0,b⟩ : DualNumber ℚ) = (⟨0,a⟩ : DualNumber ℚ)^3 -
        (⟨0,a⟩ : DualNumber ℚ) * (⟨0,b⟩ : DualNumber ℚ)^2) :
    finrank ℚ (lieSpace E.variety E.origin) = 1 := by
  have sq (a : ℚ) : (⟨0,a⟩ : DualNumber ℚ)^2 = 0 := by
    rw [sq]
    apply TrivSqZeroExt.ext
    · change (0 : ℚ) * 0 = 0
      simp
    · rw [TrivSqZeroExt.snd_mul]
      change (0 : ℚ) • a + MulOpposite.op (0 : ℚ) • a = 0
      simp
  have range_iff (a b : ℚ) : (a,b) ∈ LinearMap.range coordinates ↔ b = 0 := by
    rw [chart, pow_succ, sq, sq, zero_mul, mul_zero, sub_zero]
    constructor
    · intro h
      exact congrArg TrivSqZeroExt.snd h
    · rintro rfl
      rfl
  have second (v : lieSpace E.variety E.origin) : (coordinates v).2 = 0 :=
    (range_iff _ _).mp ⟨v,rfl⟩
  let first := (LinearMap.fst ℚ ℚ ℚ).comp coordinates
  have bij : Function.Bijective first := by
    constructor
    · intro u v h
      exact faithful (Prod.ext h ((second u).trans (second v).symm))
    · intro a
      obtain ⟨v,h⟩ := (range_iff a 0).mpr rfl
      exact ⟨v,congrArg Prod.fst h⟩
  rw [(LinearEquiv.ofBijective first bij).finrank_eq, finrank_self]

end
end Q484.TenBridge




