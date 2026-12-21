import JPackFlexAffine
import Q484.Katz.Entry77Invariants
namespace Q484.N28
open Q484.Katz WeierstrassCurve
variable {K : Type} [NormedField K] [CharZero K]
set_option maxHeartbeats 2000000 in
theorem flex_scaled_invariants (a r s t u z : K)
    (ht : t^2 = r*(r-1)*(r-a)) (hst : 2*s*t = 3*r^2-2*(1+a)*r+a)
    (hs : s^2 = 3*r-(1+a)) (hu : u^3 = 2*t) (hu0 : u ≠ 0) :
    let W := entry77AffineCurve (flexCenter s u) (flexDirection r u) a z
    u^4 * W.c₄ / 12 = (entry77LegA a).eval (z-a) ∧
    u^6 * W.c₆ / 216 = (entry77LegB a).eval (z-a) := by
  intro W
  have h₂ : u^2 * W.b₂ = 4*(3*r-(1+z)) := by
    unfold W
    rw [flex_affine_eq a r s t u z ht hst hs hu hu0]
    simp [b₂,longCoeff]
    field_simp <;> ring
  have h₄ : u^4 * W.b₄ = 2*(3*r^2-2*(1+z)*r+z) := by
    unfold W
    rw [flex_affine_eq a r s t u z ht hst hs hu hu0]
    simp [b₄,longCoeff]
    field_simp <;> ring
  have h₆ : u^6 * W.b₆ = 4*r*(r-1)*(r-z) := by
    unfold W
    rw [flex_affine_eq a r s t u z ht hst hs hu hu0]
    simp [b₆,longCoeff]
    field_simp <;> ring
  constructor
  · have h : u^4 * W.c₄ = (u^2 * W.b₂)^2 - 24*(u^4 * W.b₄) := by
      unfold c₄
      ring
    rw [h,h₂,h₄]
    simp [entry77LegA]
    ring
  · have h : u^6 * W.c₆ = -(u^2 * W.b₂)^3 + 36*(u^2 * W.b₂)*(u^4 * W.b₄) -
        216*(u^6 * W.b₆) := by
      unfold c₆
      ring
    rw [h,h₂,h₄,h₆]
    simp [entry77LegB]
    ring

end Q484.N28
