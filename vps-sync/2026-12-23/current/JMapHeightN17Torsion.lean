import Mathlib
namespace Q484.Height

/-- In the chart at the origin the pole factor cancels before evaluation. -/
theorem n17_rigidify {K : Type*} [Field K] (z q s σz σq σsum e : K)
    (hz : z ≠ 0) (hq : q ≠ 0) (hs : s ≠ 0) (hzq : z + q ≠ 0) :
    q / s * (z / (z + q) * (s / q * ((z + q) / z) *
      (σsum / (σz * σq)) * e)) = σsum / (σz * σq) * e := by
  generalize σsum / (σz * σq) = u
  field_simp

theorem n17_origin {K : Type*} [Field K] (σ : K → K) (q : K)
    (h : σ 0 = 1) (hq : σ q ≠ 0) :
    σ (0 + q) / (σ 0 * σ q) * 1 = 1 := by
  simp [h,hq]

/-- The exceptional addition formula includes nonzero points of order two. -/
theorem n17_section {G K ι : Type*} [AddCommGroup G] [Field K]
    (H : G → ι → K) (c : G → G → ι → K) (s Xq : ι → K) (X : G → K)
    (zero : ∀ i, H 0 i = 1)
    (regular : ∀ x y i, x + y ≠ 0 → H (x + y) i = H x i * H y i * c x y i)
    (origin : ∀ i, c 0 0 i = 1)
    (pair : ∀ x i, x ≠ 0 → H x i * H (-x) i = s i ^ 2 * (Xq i - X x))
    (unit : ∀ x i, x ≠ 0 → s i ^ 2 * (Xq i - X x) ≠ 0)
    (recip : ∀ x i, x ≠ 0 → c x (-x) i = (s i ^ 2 * (Xq i - X x))⁻¹) :
    (∀ x i, H x i ≠ 0) ∧
    (∀ x y i, H (x + y) i = H x i * H y i * c x y i) := by
  constructor
  · intro x i
    by_cases hx : x = 0
    · simp [hx,zero]
    intro he
    apply unit x i hx
    rw [← pair x i hx, he, zero_mul]
  · intro x y i
    by_cases h : x + y = 0
    · have hy : y = -x := by rw [← zero_add y, ← neg_add_cancel x, add_assoc, h, add_zero]
      subst y
      by_cases hx : x = 0
      · simp [hx,zero,origin]
      rw [add_neg_cancel, zero, pair x i hx, recip x i hx, mul_inv_cancel₀ (unit x i hx)]
    exact regular x y i h

/-- Iterating the same addition cocycle classifies the lifts coordinatewise. -/
theorem n17_lift_classification {G K ι : Type*} [AddCommGroup G] [Field K]
    (H : G → ι → K) (c : G → G → ι → K)
    (zero : ∀ i, H 0 i = 1) (hn : ∀ x i, H x i ≠ 0)
    (sectionLaw : ∀ x y i, H (x + y) i = H x i * H y i * c x y i)
    (T : G) (N : ℕ) (hT : N • T = 0) (lift : ℕ → ι → K)
    (init : ∀ i, lift 0 i = 1)
    (step : ∀ n i, lift (n + 1) i = lift n i * lift 1 i * c (n • T) T i) :
    (∀ i, lift N i = 1) ↔
      ∃ ζ : ι → K, (∀ i, ζ i ^ N = 1) ∧ ∀ i, lift 1 i = H T i * ζ i := by
  have iter (ζ : ι → K) (hz : ∀ i, lift 1 i = H T i * ζ i) (n : ℕ) (i : ι) :
      lift n i = H (n • T) i * ζ i ^ n := by
    induction n with
    | zero => simp [init,zero]
    | succ n ih =>
      rw [step, ih, hz, succ_nsmul, sectionLaw, pow_succ]
      ring
  constructor
  · intro h
    let ζ := fun i => lift 1 i / H T i
    have hz : ∀ i, lift 1 i = H T i * ζ i := by
      intro i
      exact (mul_div_cancel₀ (lift 1 i) (hn T i)).symm
    refine ⟨ζ, ?_, hz⟩
    intro i
    simpa only [hT,zero,one_mul] using (iter ζ hz N i).symm.trans (h i)
  · rintro ⟨ζ,hζ,hz⟩ i
    rw [iter ζ hz, hT, zero, hζ, mul_one]
end Q484.Height
