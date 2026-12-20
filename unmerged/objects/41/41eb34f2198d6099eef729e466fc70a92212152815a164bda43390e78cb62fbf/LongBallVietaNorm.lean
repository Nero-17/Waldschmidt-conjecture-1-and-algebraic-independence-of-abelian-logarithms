import Mathlib
namespace Q484.Height
open IsUltrametricDist
variable {K : Type*} [NormedField K] [IsUltrametricDist K]

theorem longBallVietaNorm (E : WeierstrassCurve K)
    (h1 : ‖E.a₁‖ ≤ 1) (h2 : ‖E.a₂‖ ≤ 1) (h3 : ‖E.a₃‖ ≤ 1)
    (h4 : ‖E.a₄‖ ≤ 1) (h6 : ‖E.a₆‖ ≤ 1)
    {r : ℝ} (hr : 0 ≤ r) (hr1 : r < 1) (l c : K) (hl : ‖l‖ ≤ r^2) (hc : ‖c‖ ≤ r^3) :
    let D := 1+E.a₂*l+E.a₄*l^2+E.a₆*l^3
    let B := E.a₂*c+2*E.a₄*l*c+3*E.a₆*l^2*c-E.a₁*l-E.a₃*l^2
    D ≠ 0 ∧ ∀ z u v w : K, ‖z‖ ≤ r → ‖u‖ ≤ r → w = l*v+c → D*(v+z+u) = -B →
      ‖v+z+u‖ ≤ r^2 ∧ ‖v‖ ≤ r ∧ ‖w‖ ≤ r^3 := by
  intro D B
  have shrink {x : K} (hx : ‖x‖ ≤ 1) (y : K) : ‖x*y‖ ≤ ‖y‖ := by
    rw [norm_mul]
    exact mul_le_of_le_one_left (norm_nonneg _) hx
  have hlt : ‖l‖ < 1 := hl.trans_lt (pow_lt_one₀ hr hr1 (by decide))
  have sq : ‖l^2‖ ≤ ‖l‖ := by rw [pow_two]; exact shrink hlt.le l
  have cube : ‖l^3‖ ≤ ‖l‖ := by rw [pow_succ]; exact shrink (sq.trans hlt.le) l
  have small : ‖E.a₂*l+(E.a₄*l^2+E.a₆*l^3)‖ < ‖(1:K)‖ := by
    rw [norm_one]
    exact ((norm_add_le_max _ _).trans (max_le (shrink h2 _)
      ((norm_add_le_max _ _).trans (max_le ((shrink h4 _).trans sq)
        ((shrink h6 _).trans cube))))).trans_lt hlt
  have den : ‖D‖ = 1 := by
    unfold D
    rw [add_assoc,add_assoc,norm_add_eq_max_of_norm_ne_norm small.ne',max_eq_left small.le,norm_one]
  have two : ‖(2 : K)‖ ≤ 1 := by simpa using norm_natCast_le_one K 2
  have three : ‖(3 : K)‖ ≤ 1 := by simpa using norm_natCast_le_one K 3
  have hc' : ‖c‖ ≤ r^2 := hc.trans (by rw [pow_succ r 2]; exact mul_le_of_le_one_right (sq_nonneg r) hr1.le)
  have hb : ‖B‖ ≤ r^2 := by
    unfold B
    simp only [sub_eq_add_neg]
    refine (norm_add_le_max _ _).trans (max_le ?_ (by rw [norm_neg]; exact (shrink h3 _).trans (sq.trans hl)))
    refine (norm_add_le_max _ _).trans (max_le ?_ (by rw [norm_neg]; exact (shrink h1 _).trans hl))
    refine (norm_add_le_max _ _).trans (max_le ?_
      ((shrink ((shrink ((shrink three _).trans h6) _).trans (sq.trans hlt.le)) _).trans hc'))
    exact (norm_add_le_max _ _).trans (max_le ((shrink h2 _).trans hc')
      ((shrink ((shrink ((shrink two _).trans h4) _).trans hlt.le) _).trans hc'))
  refine ⟨norm_ne_zero_iff.mp (by rw [den]; exact one_ne_zero),?_⟩
  intro z u v w hz hu hw he
  have he' := congrArg norm he
  rw [norm_mul,den,one_mul,norm_neg] at he'
  have hs := he'.le.trans hb
  have hv : ‖v‖ ≤ r := by
    rw [show v = v+z+u+(-u)+(-z) by abel]
    refine (norm_add_le_max _ _).trans (max_le ?_ (by simpa using hz))
    exact (norm_add_le_max _ _).trans (max_le (hs.trans (by nlinarith)) (by simpa using hu))
  refine ⟨hs,hv,?_⟩
  rw [hw]
  refine (norm_add_le_max _ _).trans (max_le ?_ hc)
  rw [norm_mul]
  exact (mul_le_mul hl hv (norm_nonneg _) (sq_nonneg r)).trans_eq (pow_succ r 2).symm
#print axioms longBallVietaNorm
end Q484.Height

