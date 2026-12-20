import Q484.Local.FlowBall
namespace Q484.ChartPhysical
open Q484.Local
variable {K R : Type} [CommRing R] [NontriviallyNormedField K]
set_option maxHeartbeats 2800000
private theorem ringChartProduct [CompleteSpace K] [CharZero K]
    (D : R →+ R) (leib : ∀ a b, D (a * b) = D a * b + a * D b)
    (ev : R →+* K) (f g : R) (z : K)
    (hf : Summable (fun n : ℕ => ‖ev (D^[n] f) * (n.factorial : K)⁻¹ * z ^ n‖))
    (hg : Summable (fun n : ℕ => ‖ev (D^[n] g) * (n.factorial : K)⁻¹ * z ^ n‖)) :
    (∑' n : ℕ, ev (D^[n] (f * g)) * (n.factorial : K)⁻¹ * z ^ n) =
    (∑' n : ℕ, ev (D^[n] f) * (n.factorial : K)⁻¹ * z ^ n) *
    (∑' n : ℕ, ev (D^[n] g) * (n.factorial : K)⁻¹ * z ^ n) := by
  rw [tsum_mul_tsum_eq_tsum_sum_range_of_summable_norm hf hg]
  apply tsum_congr
  intro n
  rw [chartLeibniz D leib, map_sum, Finset.sum_mul, Finset.sum_mul]
  refine Finset.sum_congr rfl ?_
  intro k hk
  have hkn := Nat.le_of_lt_succ (Finset.mem_range.mp hk)
  have hfac : (n.factorial : K) =
      (n.choose k : K) * (k.factorial : K) * ((n-k).factorial : K) := by
    exact_mod_cast (Nat.choose_mul_factorial_mul_factorial hkn).symm
  have hk0 : (k.factorial : K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hd0 : ((n-k).factorial : K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hn0 : (n.factorial : K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  rw [map_nsmul, nsmul_eq_mul, map_mul]
  have hz : z ^ n = z ^ k * z ^ (n-k) := by rw [← pow_add, Nat.add_sub_of_le hkn]
  rw [hz]
  field_simp
  rw [hfac]
  ring

theorem threeGridPlaceFlowN6 [CompleteSpace K] [CharZero K]
    (D : R →+ R) (leib : ∀ a b, D (a*b) = D a * b + a * D b)
    (ev : R →+* K) {δ : ℝ} (hd : 0 < δ)
    (gauss : ∀ f, ∃ M : ℝ, ∀ n : ℕ,
      ‖ev (D^[n] f) * (n.factorial : K)⁻¹‖ * δ^n ≤ M) :
    ∃ E : K → R →+* K, (∀ z f, D f = 0 → E z f = ev f) ∧
      ∀ f, HasFPowerSeriesOnBall (fun z => E z f)
        (FormalMultilinearSeries.ofScalars K (fun n : ℕ =>
          ev (D^[n] f) * (n.factorial : K)⁻¹)) 0 (ENNReal.ofReal δ) := by
  classical
  let b := fun f n => ev (D^[n] f) * (n.factorial : K)⁻¹
  let F := fun z f => ∑' n : ℕ, b f n * z^n
  have fixed (z : K) (f : R) (hf : D f = 0) : F z f = ev f := by
    unfold F
    rw [tsum_eq_single 0]
    · simp [b]
    · intro n hn
      obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
      have hz : D^[k] 0 = 0 := Function.iterate_fixed (map_zero D) k
      simp [b,Function.iterate_succ_apply,hf,hz]
  have make (z : K) : ∃ e : R →+* K, (∀ f, D f = 0 → e f = ev f) ∧
      (‖z‖ < δ → ∀ f, e f = F z f) := by
    by_cases h : ‖z‖ < δ
    · have abs (f : R) := chartAbsolute (b f) z h (gauss f).choose_spec
      have ho : D 1 = 0 := by simpa using (leib 1 1).symm
      let e : R →+* K := {
        toFun := F z
        map_one' := (fixed z 1 ho).trans (map_one ev)
        map_zero' := (fixed z 0 (map_zero D)).trans (map_zero ev)
        map_mul' := fun x y => ringChartProduct D leib ev x y z (abs x) (abs y)
        map_add' := by
          intro x y
          unfold F
          rw [← (abs x).of_norm.tsum_add (abs y).of_norm]
          apply tsum_congr
          intro n
          have ha : D^[n] (x+y) = D^[n] x + D^[n] y := by
            induction n with
            | zero => rfl
            | succ n ih => simp only [Function.iterate_succ_apply',ih,map_add]
          simp only [b,ha,map_add,add_mul] }
      exact ⟨e,fixed z,fun _ _ => rfl⟩
    · exact ⟨ev,fun _ _ => rfl,fun hh => (h hh).elim⟩
  choose E hfixed he using make
  refine ⟨E,hfixed,fun f => ?_⟩
  have h := flowBall (b f) hd (gauss f).choose_spec
  refine ⟨h.r_le,h.r_pos,?_⟩
  intro z hz
  have ht : ‖z‖ < δ := by
    rw [Metric.mem_eball,edist_dist,dist_zero_right] at hz
    exact (ENNReal.ofReal_lt_ofReal_iff hd).mp hz
  simpa only [zero_add,he z ht,F] using h.hasSum hz
#print axioms threeGridPlaceFlowN6
end Q484.ChartPhysical
