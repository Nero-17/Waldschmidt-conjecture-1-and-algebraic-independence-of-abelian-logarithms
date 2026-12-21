import JPackN25

namespace Q484.N25

theorem stopped_relation_bound {K I J : Type*} [NormedField K]
    (ultra : ∀ x y : K, ‖x + y‖ ≤ max ‖x‖ ‖y‖)
    (s : Finset I) (t : I → Finset J) (w : I → K) (f g : I → J → K)
    (B : I → J → ℝ) {ε C : ℝ} (he : 0 ≤ ε) (hC : 0 ≤ C)
    (hf : ∀ i j, ‖f i j‖ ≤ B i j) (hg : ∀ i j, ‖g i j‖ ≤ B i j)
    (herr : ∀ i j, ‖f i j - g i j‖ ≤ ε * B i j)
    (hc : ∀ i ∈ s, ‖w i‖ * (∏ j ∈ t i, B i j) ≤ C)
    (rel : (∑ i ∈ s, w i * ∏ j ∈ t i, f i j) = 0) :
    ‖∑ i ∈ s, w i * ∏ j ∈ t i, g i j‖ ≤ ε * C := by
  classical
  have hsum (u : Finset I) (hu : u ⊆ s) :
      ‖∑ i ∈ u, (w i * (∏ j ∈ t i, f i j) - w i * ∏ j ∈ t i, g i j)‖ ≤ ε * C := by
    induction u using Finset.induction_on with
    | empty => simpa using mul_nonneg he hC
    | @insert i u hi ih =>
      rw [Finset.sum_insert hi]
      refine (ultra _ _).trans (max_le ?_ (ih (fun j hj => hu (Finset.mem_insert_of_mem hj))))
      rw [← mul_sub, norm_mul]
      have hp := simultaneous_truncation ultra (t i) (f i) (g i) (B i) he (hf i) (hg i) (herr i)
      refine (mul_le_mul_of_nonneg_left hp (norm_nonneg (w i))).trans ?_
      rw [mul_left_comm]
      exact mul_le_mul_of_nonneg_left (hc i (hu (Finset.mem_insert_self _ _))) he
  have hs := hsum s (fun _ h => h)
  rw [Finset.sum_sub_distrib,rel,zero_sub,norm_neg] at hs
  exact hs

end Q484.N25
