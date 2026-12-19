import Q484.MixedSlots.ThreeShiftPoleDenN7

namespace Q484.MixedSlots
open Q484.Crystal
set_option maxHeartbeats 1200000

theorem threeShiftPoleNormalAtN7 {K : Type} [NormedField K] [IsUltrametricDist K]
    [CharZero K] (D : WeierstrassCurve.Affine K) (N : ℕ) (x y : K)
    (h₁ : ‖D.a₁‖ ≤ 1) (h₂ : ‖D.a₂‖ ≤ 1) (h₃ : ‖D.a₃‖ ≤ 1)
    (hx : ‖(N:K)^2*x‖ ≤ 1) (hy : ‖(N:K)^3*y‖ ≤ 1) :
    ‖12*(N:K)^4*(x+D.b₂/12)‖ ≤ 1 ∧
    ‖12*(N:K)^4*(2*y+D.a₁*x+D.a₃)‖ ≤ 1 := by
  have add {a b : K} (ha : ‖a‖ ≤ 1) (hb : ‖b‖ ≤ 1) : ‖a+b‖ ≤ 1 :=
    (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ha hb)
  have mul {a b : K} (ha : ‖a‖ ≤ 1) (hb : ‖b‖ ≤ 1) : ‖a*b‖ ≤ 1 := by
    rw [norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) ha).trans hb
  have np (i : ℕ) : ‖(N:K)^i‖ ≤ 1 := by
    rw [norm_pow]
    exact pow_le_one₀ (norm_nonneg _) (IsUltrametricDist.norm_natCast_le_one K N)
  have c2 : ‖(2:K)‖ ≤ 1 := by simpa using IsUltrametricDist.norm_natCast_le_one K 2
  have c4 : ‖(4:K)‖ ≤ 1 := by simpa using IsUltrametricDist.norm_natCast_le_one K 4
  have c12 : ‖(12:K)‖ ≤ 1 := by simpa using IsUltrametricDist.norm_natCast_le_one K 12
  have hb : ‖D.b₂‖ ≤ 1 := by
    change ‖D.a₁^2+4*D.a₂‖ ≤ 1
    rw [sq]
    exact add (mul h₁ h₁) (mul c4 h₂)
  constructor
  · rw [show 12*(N:K)^4*(x+D.b₂/12) =
        12*(N:K)^2*((N:K)^2*x)+(N:K)^4*D.b₂ by ring]
    exact add (mul (mul c12 (np 2)) hx) (mul (np 4) hb)
  · rw [show 12*(N:K)^4*(2*y+D.a₁*x+D.a₃) =
        12*(2*(N:K)*((N:K)^3*y)+D.a₁*(N:K)^2*((N:K)^2*x)+(N:K)^4*D.a₃) by ring]
    exact mul c12 (add (add (mul (mul c2 (IsUltrametricDist.norm_natCast_le_one K N)) hy)
      (mul (mul h₁ (np 2)) hx)) (mul (np 4) h₃))

theorem threeShiftPoleNormalN7 {V L G : Type} {M : V → Type}
    [∀ v, NormedField (M v)] [∀ v, IsUltrametricDist (M v)]
    [∀ v, CharZero (M v)] [∀ v, DecidableEq (M v)]
    (model : ∀ v, L → WeierstrassCurve.Affine (M v))
    (integral : ∀ v l, ‖(model v l).a₁‖ ≤ 1 ∧ ‖(model v l).a₂‖ ≤ 1 ∧
      ‖(model v l).a₃‖ ≤ 1 ∧ ‖(model v l).a₄‖ ≤ 1 ∧ ‖(model v l).a₆‖ ≤ 1)
    (N : ℕ) (P : ∀ v l, G → (model v l).Point) (exc : V → Finset G)
    (bound : ∀ v g, g ∉ exc v → ∀ l, P v l g ≠ 0 ∧
      ‖(N:M v)^2 * affineCoords (model v l) (P v l g) false‖ ≤ 1 ∧
      ‖(N:M v)^3 * affineCoords (model v l) (P v l g) true‖ ≤ 1) :
    ∀ v g, g ∉ exc v → ∀ l,
      let x := affineCoords (model v l) (P v l g) false
      let y := affineCoords (model v l) (P v l g) true
      P v l g ≠ 0 ∧ ‖12*(N:M v)^4*(x+(model v l).b₂/12)‖ ≤ 1 ∧
        ‖12*(N:M v)^4*(2*y+(model v l).a₁*x+(model v l).a₃)‖ ≤ 1 := by
  intro v g hg l x y
  obtain ⟨hn,hx,hy⟩ := bound v g hg l
  obtain ⟨h₁,h₂,h₃,_⟩ := integral v l
  exact ⟨hn,threeShiftPoleNormalAtN7 (model v l) N x y h₁ h₂ h₃ hx hy⟩

#print axioms threeShiftPoleNormalN7
end Q484.MixedSlots
