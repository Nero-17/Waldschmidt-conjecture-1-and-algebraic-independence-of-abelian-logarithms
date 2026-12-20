import Mathlib
open scoped NumberField
namespace Q484.Height

variable {K E G : Type} [Field K] [CharZero K] [AddCommGroup E] [AddCommGroup G]
    (π : E →+ G) (onto : Function.Surjective π) (b : E → K) (m : G → G → K)
    (a₁ : K)
    (law : ∀ a d, π a ≠ 0 → π d ≠ 0 → π a + π d ≠ 0 →
      b (a+d) = b a + b d - (m (π a) (π d) + a₁/2))

include law in
theorem axis_difference_aux (k d e : E) (hk : π k = 0) (hd : π d ≠ 0)
    (he : π e ≠ 0) (hne : π e ≠ π d) :
    b (k+d) - b d = b (k+e) - b e := by
  have hf : π (e-d) ≠ 0 := by rw [map_sub]; exact sub_ne_zero.mpr hne
  have hg : π d + π (e-d) ≠ 0 := by rwa [map_sub, add_sub_cancel]
  have h := law (k+d) (e-d) (by rwa [map_add,hk,zero_add]) hf
    (by rwa [map_add,hk,zero_add])
  have h' := law d (e-d) hd hf hg
  rw [map_add,hk,zero_add,add_assoc,add_sub_cancel] at h
  rw [add_sub_cancel] at h'
  linear_combination -h + h'

include law onto in
theorem axis_difference [Infinite G] (k d e : E) (hk : π k = 0) (hd : π d ≠ 0)
    (he : π e ≠ 0) :
    b (k+d) - b d = b (k+e) - b e := by
  obtain ⟨s,hs⟩ := (Set.finite_singleton (0 : G) |>.insert (π d) |>.insert (π e)).exists_notMem
  obtain ⟨v,rfl⟩ := onto s
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hs
  exact (axis_difference_aux π b m a₁ law k d v hk hd hs.2.2 hs.2.1).trans
    (axis_difference_aux π b m a₁ law k e v hk he hs.2.2 hs.1).symm

include law onto in
theorem axis_completion [Infinite G] (x : G → K)
    (xneg : ∀ a, a ≠ 0 → x (-a) = x a)
    (a₂ : K)
    (sq : ∀ a d, a ≠ 0 → d ≠ 0 → a+d ≠ 0 → (m a d)^2+a₁*m a d=x a+x d+x (a+d)+a₂)
    (vary : ∀ p, p ≠ 0 → ∀ c, ∃ q, q ≠ 0 ∧ p+q ≠ 0 ∧ m p q ≠ c) :
    ∃ B : E → K, (∀ a, π a ≠ 0 → B a = b a) ∧
      (∀ a d, π a ≠ 0 → π d ≠ 0 → π a + π d ≠ 0 →
        B (a+d) = B a + B d - (m (π a) (π d) + a₁/2)) ∧
      ∀ a d, π a = 0 ∨ π d = 0 ∨ π a + π d = 0 → B (a+d) = B a + B d := by
  classical
  obtain ⟨s,hs⟩ := exists_ne (0 : G)
  obtain ⟨v,rfl⟩ := onto s
  let B (k : E) := if π k = 0 then b (k+v) - b v else b k
  have off (k : E) (hk : π k ≠ 0) : B k = b k := ite_eq_right hk
  have diff (k d : E) (hk : π k = 0) (hd : π d ≠ 0) :
      B k = b (k+d) - b d := by
    unfold B
    rw [ite_eq_left hk]
    exact axis_difference π onto b m a₁ law k v d hk hs hd
  have axis (k d : E) (hk : π k = 0) : B (k+d) = B k + B d := by
    by_cases hd : π d = 0
    · rw [diff (k+d) v (by rw [map_add,hk,hd,zero_add]) hs,
        diff k (d+v) hk (by rwa [map_add,hd,zero_add]),diff d v hd hs,add_assoc]
      ring
    rw [off _ (by rwa [map_add,hk,zero_add]),diff k d hk hd,off d hd,sub_add_cancel]
  refine ⟨B,off,?_,?_⟩
  · intro a d ha hd hr
    rw [off _ (by rwa [map_add]),off a ha,off d hd,law a d ha hd hr]
  intro a d h
  by_cases ha : π a = 0
  · exact axis a d ha
  by_cases hd : π d = 0
  · rw [add_comm,axis d a hd,add_comm]
  have hr := (h.resolve_left ha).resolve_left hd
  have neg : π d = -π a := eq_neg_of_add_eq_zero_left ((add_comm _ _).trans hr)
  rw [off a ha,off d hd]
  by_contra hbad
  obtain ⟨q,hq,hrq,hne⟩ := vary (π a) ha ((b a+b d-B (a+d)-a₁)/2)
  obtain ⟨e,rfl⟩ := onto q
  have h₁ := law a e ha hq hrq
  have h₂ := law d (a+e) hd (by rwa [map_add]) (by rw [map_add,neg,neg_add_cancel_left]; exact hq)
  rw [map_add,show d+(a+e)=a+d+e by abel,h₁] at h₂
  have h₃ := diff (a+d) e (by rwa [map_add]) hq
  have h₄ := sq (π d) (π a + π e) hd hrq (by rw [neg,neg_add_cancel_left]; exact hq)
  rw [show π d + (π a + π e) = π e by rw [neg,neg_add_cancel_left],
    show x (π d) = x (π a) by rw [neg,xneg _ ha]] at h₄
  have h₅ : m (π a) (π e) + m (π d) (π a + π e) + a₁ = b a+b d-B (a+d) := by
    linear_combination h₂ + h₃
  have ht : m (π a) (π e) = m (π d) (π a + π e) := by
    apply sub_eq_zero.mp
    apply (mul_eq_zero.mp (show (m (π a) (π e) - m (π d) (π a + π e)) *
      (m (π a) (π e) + m (π d) (π a + π e) + a₁) = 0 by
      linear_combination sq _ _ ha hq hrq - h₄)).resolve_right
    rw [h₅]
    exact sub_ne_zero.mpr (Ne.symm hbad)
  apply hne
  linear_combination (h₅ + ht) / 2

end Q484.Height
