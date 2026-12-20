import Q484.SignedFull.DirectFinalJetWordMass
import Q484.PositiveSection.ZeroDeriv
import Q484.Readout.NodeMassScale

namespace Q484.Signed.Direct
open Q484.HeightGrid Q484.Smooth Q484.Mixed Q484.PositiveSection Q484.Readout Q484.Local MvPolynomial
open scoped Classical
variable {F X : Type} [Field F] [CharZero F] [Fintype X] {n : ℕ}
set_option maxHeartbeats 1800000

theorem signed_eval_mass (σ : F →ₐ[ℚ] ℂ) (p : MvPolynomial X F) (z : X → F)
    {B : ℝ} {d : ℕ} (hd : p.totalDegree ≤ d) (hz : ∀ i, ‖σ (z i)‖ ≤ B) :
    ‖σ (eval z p)‖ ≤ nodeMass σ 1 p * (max B 1)^d := by
  rw [MvPolynomial.eval_eq, map_sum, nodeMass, Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum ?_)
  intro e he
  simp only [Nat.cast_one, one_pow, Finset.prod_const_one, mul_one]
  rw [map_mul, norm_mul, map_prod, norm_prod]
  refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
  refine le_trans (b := ∏ i ∈ e.support, (max B 1)^e i) ?_ ?_
  · refine Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun i _ => ?_
    rw [map_pow, norm_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) ((hz i).trans (le_max_left _ _)) _
  · rw [Finset.prod_pow_eq_pow_sum]
    exact pow_le_pow_right₀ (le_max_right _ _) ((le_totalDegree he).trans hd)

theorem signed_fixed_word_mass (σ : F →ₐ[ℚ] ℂ) (W : Fin n → X → MvPolynomial X F)
    (f : MvPolynomial X F) (z : X → F) (J d : ℕ) (H G B : ℝ)
    (hd : f.totalDegree ≤ d) (he : ∀ i j, (W i j).totalDegree ≤ 2)
    (hG : 0 ≤ G) (hf : nodeMass σ 1 f ≤ H) (hw : ∀ i j, nodeMass σ 1 (W i j) ≤ G)
    (hz : ∀ i, ‖σ (z i)‖ ≤ B) (k : Fin n → ℕ) (hk : (∑ i, k i) ≤ J) :
    ‖σ (algebraicJet (fun i => zeroWordD W i) (aeval z) f k)‖ ≤
      (((n:ℝ)+1)*(1+Fintype.card X * G * ((d+J*2:ℕ):ℝ)))^J * H * (max B 1)^(d+J*2) := by
  have eq : eval z (mixedJetPoly W (fun _ : Unit => f) () k) =
      algebraicJet (fun i => zeroWordD W i) (aeval z) f k := by
    rw [mixedJetPoly, zeroWordSum_eval, algebraicJet]
    simp only [aeval_eq_eval, zeroWordD_word]
  rw [← eq]
  refine (signed_eval_mass σ _ z (d := d+J*2) ?_ hz).trans
    (mul_le_mul_of_nonneg_right (finalJetWordMass σ W (fun _ : Unit => f) J d 2 H G
      (fun _ => hd) he hG (fun _ => hf) hw () k hk) (by positivity))
  have step (r : ℕ) (a : Fin r → Fin n) :
      (wordDeriv (fun i p => ∑ j, W i j * pderiv j p) a f).totalDegree ≤ d + r*2 := by
    induction r with
    | zero => simpa [wordDeriv] using hd
    | succ r ih =>
      have ht := ih (Fin.init a)
      rw [← Fin.snoc_init_self a, wordDeriv_snoc]
      apply totalDegree_finsetSum_le
      intro j _
      refine (totalDegree_mul _ _).trans ((Nat.add_le_add (he _ j)
        ((flowDegree_partial _ _).trans ht)).trans ?_)
      omega
  exact zeroWordSum_degree (fun _ a (_ : Unit) =>
      wordDeriv (fun i p => ∑ j, W i j * pderiv j p) a f) J (d+J*2)
    (fun r hr a _ => (step r a).trans (by omega)) () ⟨k,(mem_discIndices n J k).mpr hk⟩

theorem signed_fixed_word_sum (σ : F →ₐ[ℚ] ℂ) (W : Fin n → X → MvPolynomial X F)
    (f : MvPolynomial X F) (z : X → F) (J d : ℕ) (H G B : ℝ)
    (hd : f.totalDegree ≤ d) (he : ∀ i j, (W i j).totalDegree ≤ 2)
    (hG : 0 ≤ G) (hf : nodeMass σ 1 f ≤ H) (hw : ∀ i j, nodeMass σ 1 (W i j) ≤ G)
    (hz : ∀ i, ‖σ (z i)‖ ≤ B) :
    ∑ k ∈ discIndices n J, ‖σ (algebraicJet (fun i => zeroWordD W i) (aeval z) f k)‖ ≤
      ((J:ℝ)+1)^n * ((((n:ℝ)+1)*(1+Fintype.card X * G * ((d+J*2:ℕ):ℝ)))^J * H *
        (max B 1)^(d+J*2)) := by
  have hH := (nodeMass_pos₀ σ 1 f).trans hf
  refine (Finset.sum_le_sum fun k hk => signed_fixed_word_mass σ W f z J d H G B hd he hG hf hw hz
    k ((mem_discIndices n J k).mp hk)).trans ?_
  rw [Finset.sum_const, nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast nodeDiscCount n J) (by positivity)

#print axioms signed_fixed_word_mass
#print axioms signed_fixed_word_sum
end Q484.Signed.Direct
