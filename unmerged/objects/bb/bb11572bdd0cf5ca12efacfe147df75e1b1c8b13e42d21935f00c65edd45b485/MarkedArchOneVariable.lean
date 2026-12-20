import Q484.HeightComplex.MarkedLaurentStep
import Q484.HeightComplex.MarkedLaurentFirst
import Q484.HeightComplex.PoleMarks
import Q484.HeightFull.MarkedArchClassical
namespace Q484.Height.FW
open Filter Topology
open scoped Classical
set_option maxHeartbeats 1200000
private theorem tail_bound (f : ℕ → ℂ) (v : ℂ) (D : ℝ) (hd : 0 ≤ D)
    (hf : Tendsto f atTop (𝓝 v))
    (hs : ∀ j : ℕ, 1 ≤ j → ‖f (j+1) - f j‖ ≤ D * (1/2)^(j+1))
    (M : ℕ) (hm : 1 ≤ M) : ‖f M - v‖ ≤ D * (1/2)^M := by
  apply le_of_tendsto (tendsto_const_nhds.sub hf).norm
  filter_upwards [eventually_ge_atTop M] with n hn
  suffices ‖f M - f n‖ + D * (1/2)^n ≤ D * (1/2)^M by
    exact le_trans (le_add_of_nonneg_right (by positivity)) this
  induction n, hn using Nat.le_induction with
  | base => simp
  | succ n hn ih =>
    have h := dist_triangle (f M) (f n) (f (n+1))
    simp only [dist_eq_norm] at h
    rw [norm_sub_rev (f n) (f (n+1))] at h
    have hh := hs n (hm.trans hn)
    rw [pow_succ] at hh ⊢
    linarith

theorem oneVariable_of_laurent {P : Periods} {S : Finset ℂ}
    (hex : LaurentExpansion P S) (hc : LaurentCauchy P S) : OneVariable P S := by
  obtain ⟨C,r₀,hC,hr₀,H⟩ := hc
  have cp : 0 ≤ C := by linarith
  refine ⟨1 + S.card * C + (S.erase 0).card * C,r₀,by
    exact le_add_of_le_of_nonneg (le_add_of_nonneg_right (by positivity)) (by positivity),hr₀,?_⟩
  intro L r B hyp hr hb M hm
  have bp : 0 ≤ B := by linarith
  have rp := hyp.small.1
  obtain ⟨c,hc,lim⟩ := hex L r B hyp hb
  obtain ⟨⟨w,hw,hpole⟩,upper⟩ := H r rp hr
  have tail (z : ℂ) (hz : away P S (4*r) z) (n : ℕ) (hn : 1 ≤ n) :
      ‖partialLaurent P S c z n - L z‖ ≤ S.card * C * B * (1/2)^n := by
    refine tail_bound _ _ _ (by positivity) (lim z hz) ?_ n hn
    intro j hj
    rw [partialLaurent_step hj]
    refine (norm_sum_le _ _).trans ?_
    calc
      _ ≤ ∑ _u ∈ S, C * B * (1/2 : ℝ)^(j+1) := by
        apply Finset.sum_le_sum
        intro u hu
        rw [norm_mul]
        refine (mul_le_mul (hc u hu j) (upper z hz u hu j hj) (norm_nonneg _) (by positivity)).trans ?_
        rw [mul_pow,div_pow,one_pow]
        exact le_of_eq (by field_simp)
      _ = _ := by rw [Finset.sum_const,nsmul_eq_mul]; ring
  refine ⟨c,?_,?_,?_⟩
  · have hh := tail w hw 1 le_rfl
    rw [partialLaurent_first] at hh
    have hw' : away P S r w := fun u hu k => by linarith [hw u hu k]
    have hs : ‖∑ u ∈ S.erase 0, c (some (u,0)) * poleTerm P u 0 w‖ ≤
        (S.erase 0).card * (B * C) := by
      refine (norm_sum_le _ _).trans ?_
      rw [← nsmul_eq_mul, ← Finset.sum_const]
      refine Finset.sum_le_sum fun u hu => ?_
      rw [norm_mul]
      have hu' := hc u (Finset.mem_of_mem_erase hu) 0
      simp only [zero_add,pow_one] at hu'
      exact mul_le_mul (hu'.trans (mul_le_of_le_one_right bp hyp.small.2)) (hpole u hu)
        (norm_nonneg _) bp
    let a := ∑ u ∈ S.erase 0, c (some (u,0)) * poleTerm P u 0 w
    have ht := dist_triangle (c none + a) (L w) a
    simp only [dist_eq_norm] at ht
    rw [add_sub_cancel_right, norm_sub_rev (L w) a] at ht
    have ht' := norm_sub_le a (L w)
    dsimp only [a] at ht ht'
    norm_num at hh
    nlinarith [hyp.bound w hw',show 0 ≤ (S.card : ℝ) * C * B by positivity]
  · intro u j hj
    refine hc u ?_ j
    simp [terms] at hj
    grind
  · intro z hz
    refine (tail z hz M hm).trans ?_
    gcongr
    linarith [show 0 ≤ ((S.erase 0).card : ℝ) * C by positivity]

theorem markedArchOneVariable {I : Type} {J : I → Type} [∀ i, Fintype (J i)]
    (P : Periods) (E : MarkedProjection.EllipticChart J)
    (hex : ∀ S, 0 ∈ S → LaurentExpansion P S)
    (hc : ∀ S, 0 ∈ S → LaurentCauchy P S) (i : I) :
    OneVariable P (hpPoleMarks E i) :=
  oneVariable_of_laurent (hex _ (hpPoleOrigin E i)) (hc _ (hpPoleOrigin E i))

#print axioms markedArchOneVariable
end Q484.Height.FW
