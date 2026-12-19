import Q484.MixedSlots.ThreeGridMarkedSlopeNormN7

namespace Q484.ChartPhysical
open Q484.MixedSlots Q484.Crystal IsUltrametricDist
variable {K : Type} [NormedField K] [CharZero K] [IsUltrametricDist K]
  [DecidableEq K]

theorem threeGridMarkedRadiusN7 (W : WeierstrassCurve.Affine K) (a N : ℕ)
    (hn : 0 < N) (hb : ‖W.b₂‖ ≤ 1) :
    let r := ‖(12:K)*(N:K)‖⁻¹
    0 ≤ r ∧ ‖(a:K)*12*(N:K)^4‖ * r ≤ 1 ∧
      ∀ P : W.Point, ‖(N:K)^2 * affineCoords W P false‖ ≤ 1 →
        ‖movingXN7 W P‖ ≤ r^2 := by
  have hd : 0 < ‖(12:K)*(N:K)‖ :=
    norm_pos_iff.mpr (mul_ne_zero (by norm_num) (Nat.cast_ne_zero.mpr hn.ne'))
  have mul {x y : K} (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1) : ‖x*y‖ ≤ 1 := by
    rw [norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) hx).trans hy
  have h12 : ‖(12:K)‖ ≤ 1 := by simpa using norm_natCast_le_one K 12
  have hN := norm_natCast_le_one K N
  refine ⟨(inv_pos.mpr hd).le, ?_, ?_⟩
  · have h : ‖(a:K)*(N:K)^3‖ ≤ 1 := by
      have h := norm_natCast_le_one K (a*N^3)
      push_cast at h
      exact h
    rw [show (a:K)*12*(N:K)^4 = (a*(N:K)^3)*(12*(N:K)) by ring,
      norm_mul, mul_assoc, mul_inv_cancel₀ hd.ne', mul_one]
    exact h
  · intro P hx
    have h : ‖((12:K)*(N:K))^2 * movingXN7 W P‖ ≤ 1 := by
      rw [show ((12:K)*(N:K))^2 * movingXN7 W P =
        12*12*((N:K)^2 * affineCoords W P false) + 12*(N:K)*(N:K)*W.b₂ by
          unfold movingXN7
          ring]
      exact (norm_add_le_max _ _).trans
        (max_le (mul (mul h12 h12) hx) (mul (mul (mul h12 hN) hN) hb))
    rw [norm_mul, norm_pow, mul_comm] at h
    rw [inv_pow, ← one_div]
    exact (le_div_iff₀ (pow_pos hd 2)).mpr h

theorem threeGridMarkedRadiusAtN7 (W : WeierstrassCurve.Affine K) (a N : ℕ)
    (hn : 0 < N) (hb : ‖W.b₂‖ ≤ 1) (T P : W.Point)
    (nt : T ≠ 0) (np : P ≠ 0) (ne : T ≠ -P) (hx : movingXN7 W T ≠ movingXN7 W P)
    (tx : ‖(N:K)^2 * affineCoords W T false‖ ≤ 1)
    (px : ‖(N:K)^2 * affineCoords W P false‖ ≤ 1)
    (sx : ‖(N:K)^2 * affineCoords W (T+P) false‖ ≤ 1)
    (t p s : K) (ht : ‖12*(N:K)^4*t‖ ≤ 1) (hp : ‖(a:K)*p‖ ≤ 1)
    (law : s = t + p - (movingYN7 W T - movingYN7 W P) /
      (2*(movingXN7 W T - movingXN7 W P))) :
    ‖((a*(12*N^4):ℕ):K)*s‖ ≤ 1 := by
  obtain ⟨hr,hs,h⟩ := threeGridMarkedRadiusN7 W a N hn hb
  refine threeGridMarkedNormAtN7 a N t p _ s ht hp ?_ law
  rw [norm_mul]
  exact (mul_le_mul_of_nonneg_left
    (threeGridMovingSlopeLocalN7 W T P nt np ne hx _ hr (h T tx) (h P px) (h _ sx))
    (norm_nonneg _)).trans hs

#print axioms threeGridMarkedRadiusN7
#print axioms threeGridMarkedRadiusAtN7
end Q484.ChartPhysical
