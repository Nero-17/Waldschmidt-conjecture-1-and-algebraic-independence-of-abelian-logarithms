import Q484.HeightComplex.GridNodeMass
import Q484.MixedFull.JetPolynomialCost
import Q484.Readout.FlowMass
import Q484.Quant.Support

namespace Q484.Signed.Direct
open Q484.HeightGrid Q484.Smooth Q484.Mixed Q484.PositiveSection Q484.Readout MvPolynomial
open scoped Classical
set_option maxHeartbeats 2500000
variable {F ρ U : Type} [Field F] [CharZero F] [Fintype ρ] {n : ℕ}

theorem finalJetWordMass (σ : F →ₐ[ℚ] ℂ) (W : Fin n → ρ → MvPolynomial ρ F)
    (q : U → MvPolynomial ρ F) (J d e : ℕ) (H G : ℝ)
    (hd : ∀ u, (q u).totalDegree ≤ d) (he : ∀ i j, (W i j).totalDegree ≤ e)
    (hG : 0 ≤ G) (hq : ∀ u, nodeMass σ 1 (q u) ≤ H) (hw : ∀ i j, nodeMass σ 1 (W i j) ≤ G)
    (u : U) (k : Fin n → ℕ) (hk : (∑ i, k i) ≤ J) :
    nodeMass σ 1 (mixedJetPoly W q u k) ≤
      (((n:ℝ)+1)*(1+Fintype.card ρ * G * ((d+J*e:ℕ):ℝ)))^J * H := by
  let B := 1 + Fintype.card ρ * G * ((d+J*e:ℕ):ℝ)
  have hB : 1 ≤ B := le_add_of_nonneg_right (by positivity)
  have hH := (nodeMass_pos₀ σ 1 (q u)).trans (hq u)
  simp only [gridNodeSimplex] at hw hq ⊢
  have step (r : ℕ) (hr : r ≤ J) (a : Fin r → Fin n) :
      let p := wordDeriv (fun i p => ∑ j, W i j * pderiv j p) a (q u)
      p.totalDegree ≤ d + r*e ∧ simplexMass (MvPolynomial.map σ.toRingHom p) ≤ B^r * H := by
    induction r with
    | zero => simpa [wordDeriv] using And.intro (hd u) (hq u)
    | succ r ih =>
      obtain ⟨hp,hm⟩ := ih (by omega) (Fin.init a)
      rw [← Fin.snoc_init_self a, wordDeriv_snoc]
      constructor
      · apply totalDegree_finsetSum_le
        intro j _
        refine (totalDegree_mul _ _).trans ((Nat.add_le_add (he _ j)
          ((flowDegree_partial _ _).trans hp)).trans ?_)
        rw [Nat.succ_mul]
        omega
      · refine (flowMass_step σ.toRingHom _ hG (hw _) _).trans ?_
        have ht := hp.trans (Nat.add_le_add_left (Nat.mul_le_mul_right e (show r ≤ J by omega)) d)
        rw [pow_succ',mul_assoc B (B^r) H]
        refine mul_le_mul ?_ hm (simplexMass_nonneg _) (zero_le_one.trans hB)
        exact (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr ht) (by positivity)).trans
          (le_add_of_nonneg_left zero_le_one)
  unfold mixedJetPoly zeroWordSum wordCoefficient
  rw [map_sum]
  refine (simplexMass_sum _ _).trans ((Finset.sum_le_sum (g := fun _ => B^J * H) ?_).trans ?_)
  · intro a _
    split
    · rw [map_mul,map_C]
      refine (simplexMass_mul _ _).trans ((mul_le_of_le_one_left (simplexMass_nonneg _)
        ((simplexMass_C _).trans ?_)).trans ((step _ hk a).2.trans
          (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hB hk) hH)))
      rw [map_inv₀, norm_inv, map_natCast, Complex.norm_natCast]
      exact inv_le_one_of_one_le₀ (by exact_mod_cast Nat.factorial_pos _)
    · rw [map_zero]
      have hb := zero_le_one.trans hB
      simp only [simplexMass, support_zero, Finset.sum_empty]
      positivity
  · rw [Finset.sum_const,nsmul_eq_mul,Finset.card_univ,Fintype.card_fun,
      Fintype.card_fin,Fintype.card_fin,Nat.cast_pow,mul_pow ((n:ℝ)+1),mul_assoc]
    have hb := zero_le_one.trans hB
    exact mul_le_mul_of_nonneg_right
      ((pow_le_pow_left₀ (Nat.cast_nonneg n) (le_add_of_nonneg_right zero_le_one) _).trans
        (pow_le_pow_right₀ (by simp) hk)) (by positivity)

theorem finalJetCoeffMass (σ : F →ₐ[ℚ] ℂ) (p : MvPolynomial ρ F) {d : ℕ} {H : ℝ}
    (hd : p.totalDegree ≤ d) (hc : ∀ m, ‖σ (p.coeff m)‖ ≤ H) :
    nodeMass σ 1 p ≤ ((d:ℝ)+1)^Fintype.card ρ * H := by
  rw [gridNodeSimplex,simplexMass,support_map_of_injective p σ.injective]
  refine (Finset.sum_le_sum (g := fun _ => H) (fun m _ => by rw [coeff_map]; exact hc m)).trans ?_
  rw [Finset.sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast Q484.Quant.supportCardBound p hd)
    ((norm_nonneg _).trans (hc 0))

#print axioms finalJetWordMass
#print axioms finalJetCoeffMass
end Q484.Signed.Direct
