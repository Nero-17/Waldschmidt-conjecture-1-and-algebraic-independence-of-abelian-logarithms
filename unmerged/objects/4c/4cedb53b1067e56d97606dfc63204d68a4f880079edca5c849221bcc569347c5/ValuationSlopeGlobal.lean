import Q484.HeightFull.ValuationSlope
import Q484.HeightFull.DivisionDistributionMixed
open scoped NumberField
namespace Q484.Height

open scoped Classical
variable {K E G : Type} [Field K] [CharZero K] [AddCommGroup E] [AddCommGroup G]
  (O : ValuationSubring K) {a₁ a₂ a₃ a₄ a₆ : K}

noncomputable def slopeTerm (x y : G → K) (p : G) : K :=
  if x p ∈ O then 0 else y p / x p

noncomputable def shiftedSlopeTerm (x y : G → K) (a₁ : K) (p : G) : K :=
  if p = 0 then 0 else slopeTerm O x y p + a₁/2

set_option maxHeartbeats 2000000 in
theorem valuation_slope_all
    (h₁ : a₁ ∈ O) (h₂ : a₂ ∈ O) (h₃ : a₃ ∈ O) (h₄ : a₄ ∈ O) (h₆ : a₆ ∈ O)
    (π : E →+ G) (b : E → K) (m : G → G → K)
    (law : ∀ a d, π a ≠ 0 → π d ≠ 0 → π a + π d ≠ 0 →
      b (a+d) = b a + b d - (m (π a) (π d) + a₁/2))
    (axis : ∀ a d, π a = 0 ∨ π d = 0 ∨ π a + π d = 0 → b (a+d) = b a + b d)
    (x y : G → K)
    (eqn : ∀ a, a ≠ 0 → (y a)^2+a₁*x a*y a+a₃*y a=(x a)^3+a₂*(x a)^2+a₄*x a+a₆)
    (xneg : ∀ a, a ≠ 0 → x (-a) = x a)
    (chord : ∀ a d, a ≠ 0 → d ≠ 0 → x a ≠ x d → m a d*(x a-x d)=y a-y d)
    (sq : ∀ a d, a ≠ 0 → d ≠ 0 → a+d ≠ 0 → (m a d)^2+a₁*m a d=x a+x d+x (a+d)+a₂)
    (formal : ∀ {p q}, x p ∉ O → x q ∉ O → x (p+q) ∉ O → p ≠ 0 → q ≠ 0 → p+q ≠ 0 →
      m p q - y p/x p - y q/x q + y (p+q)/x (p+q) ∈ O)
    (a d : E) (np : π a ≠ 0) (nq : π d ≠ 0) (nr : π a + π d ≠ 0) :
    m (π a) (π d) - slopeTerm O x y (π a) - slopeTerm O x y (π d) +
      slopeTerm O x y (π a + π d) ∈ O := by
  have mix {p q : G} (hp : x p ∉ O) (hq : x q ∈ O)
      (n : p ≠ 0) (n' : q ≠ 0) (n'' : p+q ≠ 0) :
      m p q - y p/x p ∈ O ∧ x (p+q) ∈ O := by
    have c := chord p q n n' (fun e => hp (e.symm ▸ hq))
    exact ⟨valuation_mixed O h₁ h₂ h₃ h₄ h₆ (eqn p n) (eqn q n') hp hq c,
      valuation_mixed_x O h₁ h₂ h₃ h₄ h₆ (eqn p n) (eqn q n') hp hq c (sq p q n n' n'')⟩
  unfold slopeTerm
  by_cases hp : x (π a) ∈ O
  · by_cases hq : x (π d) ∈ O
    · rw [ite_eq_left hp,ite_eq_left hq,sub_zero,sub_zero]
      by_cases hr : x (π a + π d) ∈ O
      · rw [ite_eq_left hr,add_zero]
        exact valuation_regular O h₁ h₂ hp hq hr (sq _ _ np nq nr)
      rw [ite_eq_right hr]
      have h := law (a+d) (-d) (by rwa [map_add]) (by simpa using nq) (by simpa using np)
      rw [add_neg_cancel_right, map_add, map_neg, law a d np nq nr] at h
      have hy := axis d (-d) (Or.inr (Or.inr (by simp)))
      have hz := axis 0 0 (Or.inl (map_zero π))
      rw [zero_add] at hz
      rw [add_neg_cancel] at hy
      have he : m (π a) (π d) = -a₁ - m (π a + π d) (-π d) := by
        linear_combination h - hy - hz
      have hv := (mix hr (show x (-π d) ∈ O by rwa [xneg _ nq]) nr
        (neg_ne_zero.mpr nq) (by simpa using np)).1
      rw [he,show -a₁ - m (π a + π d) (-π d) + y (π a + π d) / x (π a + π d) =
        -a₁ - (m (π a + π d) (-π d) - y (π a + π d) / x (π a + π d)) by ring]
      exact O.toSubring.sub_mem (O.toSubring.neg_mem h₁) hv
    have he : m (π a) (π d) = m (π d) (π a) := by
      have h := law d a nq np (by rwa [add_comm])
      rw [add_comm d a,law a d np nq nr] at h
      linear_combination -h
    obtain ⟨hv,hr⟩ := mix hq hp nq np (by rwa [add_comm])
    rw [add_comm (π d)] at hr
    rw [ite_eq_left hp,ite_eq_right hq,ite_eq_left hr,he,sub_zero,add_zero]
    exact hv
  by_cases hq : x (π d) ∈ O
  · obtain ⟨hv,hr⟩ := mix hp hq np nq nr
    rw [ite_eq_right hp,ite_eq_left hq,ite_eq_left hr,sub_zero,add_zero]
    exact hv
  have hr : x (π a + π d) ∉ O := by
    intro he
    have hn : x (-π a) ∉ O := by rwa [xneg _ np]
    have hv := (mix hn he (neg_ne_zero.mpr np) nr (by simpa using nq)).2
    rw [neg_add_cancel_left] at hv
    exact hq hv
  rw [ite_eq_right hp,ite_eq_right hq,ite_eq_right hr]
  exact formal hp hq hr np nq nr

set_option maxHeartbeats 2000000 in
theorem valuation_corrected_add
    (h₁ : a₁ ∈ O) (h₂ : a₂ ∈ O) (h₃ : a₃ ∈ O) (h₄ : a₄ ∈ O) (h₆ : a₆ ∈ O)
    (π : E →+ G) (onto : Function.Surjective π) (b : E → K) (m : G → G → K)
    (law : ∀ a d, π a ≠ 0 → π d ≠ 0 → π a + π d ≠ 0 →
      b (a+d) = b a + b d - (m (π a) (π d) + a₁/2))
    (axis : ∀ a d, π a = 0 ∨ π d = 0 ∨ π a + π d = 0 → b (a+d) = b a + b d)
    (x y : G → K)
    (eqn : ∀ a, a ≠ 0 → (y a)^2+a₁*x a*y a+a₃*y a=(x a)^3+a₂*(x a)^2+a₄*x a+a₆)
    (xneg : ∀ a, a ≠ 0 → x (-a) = x a)
    (chord : ∀ a d, a ≠ 0 → d ≠ 0 → x a ≠ x d → m a d*(x a-x d)=y a-y d)
    (sq : ∀ a d, a ≠ 0 → d ≠ 0 → a+d ≠ 0 → (m a d)^2+a₁*m a d=x a+x d+x (a+d)+a₂)
    (yneg : ∀ a, a ≠ 0 → y (-a) = -y a-a₁*x a-a₃)
    {s : G} (hs : s ≠ 0) (xs : x s ∈ O) (a d : E) :
    (b (a+d) - shiftedSlopeTerm O x y a₁ (π (a+d))) -
      ((b a - shiftedSlopeTerm O x y a₁ (π a)) +
        (b d - shiftedSlopeTerm O x y a₁ (π d))) ∈ O := by
  rw [map_add]
  by_cases np : π a = 0
  · rw [axis a d (Or.inl np),np,zero_add,show shiftedSlopeTerm O x y a₁ 0 = 0 by
      simp [shiftedSlopeTerm]]
    convert (show (0 : K) ∈ O from O.toSubring.zero_mem) using 1
    <;> ring
  by_cases nq : π d = 0
  · rw [axis a d (Or.inr (Or.inl nq)),nq,add_zero,show shiftedSlopeTerm O x y a₁ 0 = 0 by
      simp [shiftedSlopeTerm]]
    convert (show (0 : K) ∈ O from O.toSubring.zero_mem) using 1
    <;> ring
  unfold shiftedSlopeTerm
  rw [ite_eq_right np,ite_eq_right nq]
  by_cases nr : π a + π d = 0
  · rw [ite_eq_left nr,axis a d (Or.inr (Or.inr nr))]
    have hv : slopeTerm O x y (π a) + slopeTerm O x y (π d) ∈ O := by
      rw [show π d = -π a from eq_neg_of_add_eq_zero_left ((add_comm _ _).trans nr)]
      unfold slopeTerm
      rw [xneg _ np]
      by_cases he : x (π a) ∈ O
      · rw [ite_eq_left he,ite_eq_left he,zero_add]
        exact O.toSubring.zero_mem
      rw [ite_eq_right he,ite_eq_right he]
      exact valuation_opposite O h₁ h₃ he (yneg _ np)
    convert valuation_shift_opposite O h₁ hv using 1
    <;> ring
  rw [ite_eq_right nr,law a d np nq nr]
  have h := valuation_slope_all O h₁ h₂ h₃ h₄ h₆ π b m law axis x y eqn xneg chord sq
    (fun hp hq hr np' nq' nr' => formal_slope_chart O h₁ h₂ h₃ h₄ h₆ π onto b m _ law
      x y eqn xneg chord sq hs xs hp hq hr np' nq' nr') a d np nq nr
  have neg {v : K} (hv : v ∈ O) : -v ∈ O := O.toSubring.neg_mem hv
  convert neg (valuation_shift_slope (a₁ := a₁) O h) using 1
  <;> ring

end Q484.Height
