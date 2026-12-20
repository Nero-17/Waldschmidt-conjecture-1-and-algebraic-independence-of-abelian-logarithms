import Mathlib

namespace Q484.HeightDisk

theorem genericAdd {K : Type*} [NontriviallyNormedField K] [IsUltrametricDist K]
    {G : Type*} [AddCommGroup G] (f : K → G) (h : K → K) {r : ℝ} (hr : 0 < r)
    (hf : f 0 = 0)
    (hinj : ∀ a b : K, ‖a‖ ≤ r → ‖b‖ ≤ r → a ≠ 0 → b ≠ 0 → h a = h b → b = a ∨ b = -a)
    (hadd : ∀ a b : K, ‖a‖ ≤ r → ‖b‖ ≤ r → a ≠ 0 → b ≠ 0 → a^2 ≠ b^2 → h a ≠ h b →
      f (a+b) = f a + f b)
    (a b : K) (ha : ‖a‖ ≤ r) (hb : ‖b‖ ≤ r) : f (a+b) = f a + f b := by
  by_cases az : a = 0
  · simp [az, hf]
  by_cases bz : b = 0
  · simp [bz, hf]
  have add : ∀ u v : K, ‖u‖ ≤ r → ‖v‖ ≤ r → u ≠ 0 → v ≠ 0 →
      u ≠ v → u ≠ -v → f (u+v) = f u + f v := by
    intro u v hu hv uz vz ne no
    apply hadd u v hu hv uz vz
    · intro e
      exact (sq_eq_sq_iff_eq_or_eq_neg.mp e).elim ne no
    · intro e
      rcases hinj u v hu hv uz vz e with e'|e'
      · exact ne e'.symm
      · exact no (by rw [e', neg_neg])
  have avoid : ∀ u : K, ∀ᶠ t in nhdsWithin (0 : K) ({0} : Set K)ᶜ, t ≠ u := by
    intro u
    by_cases hu : (0 : K) = u
    · subst u
      exact self_mem_nhdsWithin
    exact (eventually_ne_nhds hu).filter_mono nhdsWithin_le_nhds
  have small : ∀ᶠ t in nhdsWithin (0 : K) ({0} : Set K)ᶜ, ‖t‖ < r := by
    simpa only [Metric.mem_ball, dist_zero_right] using
      (Filter.eventually_mem_set.mpr (mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds (0 : K) hr) :
        Metric.ball (0 : K) r ∈ nhdsWithin (0 : K) ({0} : Set K)ᶜ))
  obtain ⟨t, ht, tz, ta, tna, td, tn, ts, tns⟩ :=
    (small.and ((avoid 0).and ((avoid a).and ((avoid (-a)).and ((avoid (b-a)).and
      ((avoid (-b-a)).and ((avoid (a+b)).and (avoid (-(a+b)))))))))).exists
  have hta := add t a ht.le ha tz az ta tna
  have hat := (IsUltrametricDist.norm_add_le_max t a).trans (max_le ht.le ha)
  have hab := (IsUltrametricDist.norm_add_le_max a b).trans (max_le ha hb)
  have he := add (t+a) b hat hb (fun e => tna (by linear_combination e)) bz
    (fun e => td (by linear_combination e)) (fun e => tn (by linear_combination e))
  have hs : f (t+(a+b)) = f t + f (a+b) := by
    by_cases hz : a+b = 0
    · simp [hz,hf]
    exact add t (a+b) ht.le hab tz hz ts tns
  rw [add_assoc, hs, hta, add_assoc] at he
  exact add_left_cancel he

end Q484.HeightDisk


