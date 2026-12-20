import Mathlib

namespace Q484.HeightDisk

theorem chart_onto {K : Type*} [NormedField K] [CompleteSpace K] [IsUltrametricDist K]
    (f : K → K) (hf : f 0 = 0) {r c : ℝ} (hr : 0 ≤ r) (hc : 0 ≤ c) (hc' : c < 1)
    (h : ∀ x y : K, ‖x‖ ≤ r → ‖y‖ ≤ r →
      ‖(f x - x) - (f y - y)‖ ≤ c * ‖x - y‖)
    (z : K) (hz : ‖z‖ ≤ r) : ∃ x : K, ‖x‖ ≤ r ∧ f x = z := by
  let D := {x : K | ‖x‖ ≤ r}
  have hD : IsClosed D := isClosed_le continuous_norm continuous_const
  letI : CompleteSpace D := hD.completeSpace_coe
  letI : Nonempty D := ⟨⟨z,hz⟩⟩
  let g : D → D := fun x => ⟨z + -(f x - x.val), by
    have ht := h x 0 x.property (by simpa using hr)
    simp only [hf, sub_zero] at ht
    apply (IsUltrametricDist.norm_add_le_max _ _).trans
    rw [norm_neg]
    exact max_le hz (ht.trans ((mul_le_of_le_one_left (norm_nonneg _) hc'.le).trans x.property))⟩
  have hg : ContractingWith ⟨c,hc⟩ g := by
    refine ⟨show c < 1 from hc', LipschitzWith.of_dist_le_mul fun x y => ?_⟩
    change dist (z + -(f x - x.val)) (z + -(f y - y.val)) ≤ c * dist x.val y.val
    rw [dist_add_left, dist_neg_neg, dist_eq_norm, dist_eq_norm]
    exact h _ _ x.property y.property
  let x : D := ContractingWith.fixedPoint g hg
  have heq : g x = x := ContractingWith.fixedPoint_isFixedPt hg
  have he := congrArg (fun w : D => w.val) heq
  change z + -(f x.val - x.val) = x.val at he
  refine ⟨x.val, x.property, ?_⟩
  linear_combination -he

end Q484.HeightDisk
