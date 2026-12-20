import Q484.JointCrystal.ManyPairSymbolicExpand
import Q484.JointCrystal.ManyPairSymbolicJet
import Q484.HeightFull.ChosenSignedFixedWordMass

namespace Q484.JointCrystal
open Q484.HeightGrid Q484.Smooth Q484.Mixed Q484.PositiveSection Q484.Readout MvPolynomial Q484.Signed.Direct
open scoped Classical
noncomputable section
set_option maxHeartbeats 2400000
variable {F ρ V : Type} [Field F] [CharZero F] [Fintype ρ] {n : ℕ}

theorem manyPairFieldPrice (Z : Fin n → Fin n → MvPolynomial V F) (x : ρ → F)
    (σ : F →ₐ[ℚ] ℂ) (W : Fin n → ρ → MvPolynomial ρ F)
    (f : MvPolynomial ρ F) (J d e : ℕ) (H G : ℝ)
    (hd : f.totalDegree ≤ d) (he : ∀ i j, (W i j).totalDegree ≤ e)
    (hG : 0 ≤ G) (hq : nodeMass σ 1 f ≤ H) (hw : ∀ i j, nodeMass σ 1 (W i j) ≤ G)
    {B X : ℝ} (hB : 0 ≤ B) (hZ : ∀ i j, nodeMass σ 1 (Z i j) ≤ B) (hx : ∀ i, ‖σ (x i)‖ ≤ X) (k : Fin n → ℕ) (hk : (∑ i, k i) ≤ J) :
    nodeMass σ 1 (manyPairFieldJet Z W f x k) ≤
      (1+(n:ℝ)*(n*B))^J * ((1+Fintype.card ρ * G * ((d+J*e:ℕ):ℝ))^J * H * (max X 1)^(d+J*e)) := by
  let R := 1 + Fintype.card ρ * G * ((d+J*e:ℕ):ℝ)
  have hR : 1 ≤ R := le_add_of_nonneg_right (by positivity)
  have hH := (nodeMass_pos₀ σ 1 f).trans hq
  simp only [gridNodeSimplex] at hw hq hZ ⊢
  have step (r : ℕ) (hr : r ≤ J) (a : Fin r → Fin n) :
      let p := wordDeriv (fun i p => ∑ j, W i j * pderiv j p) a f
      p.totalDegree ≤ d + r*e ∧ simplexMass (MvPolynomial.map σ.toRingHom p) ≤ R^r * H := by
    induction r with
    | zero => simpa [wordDeriv] using And.intro hd hq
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
        rw [pow_succ',mul_assoc R (R^r) H]
        refine mul_le_mul ?_ hm (simplexMass_nonneg _) (zero_le_one.trans hR)
        exact (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr ht) (by positivity)).trans
          (le_add_of_nonneg_left zero_le_one)
  have hR₀ := zero_le_one.trans hR
  refine (manyPairFieldJet_mass Z W f x k σ.toRingHom hB
    (show 0 ≤ R^J * H * (max X 1)^(d+J*e) by positivity) hZ ?_).trans ?_
  · intro b
    rw [map_mul,norm_mul,map_inv₀,norm_inv,map_natCast,Complex.norm_natCast]
    refine (mul_le_of_le_one_left (norm_nonneg _) (inv_le_one_of_one_le₀
      (by exact_mod_cast Nat.factorial_pos _))).trans ?_
    obtain ⟨hp,hm⟩ := step _ hk b
    refine (signed_eval_mass σ _ x hp hx).trans (mul_le_mul ?_ ?_ (by positivity) (by positivity))
    · rw [gridNodeSimplex]
      exact hm.trans (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hR hk) hH)
    · exact pow_le_pow_right₀ (le_max_right _ _) (Nat.add_le_add_left (Nat.mul_le_mul_right e hk) d)
  · exact mul_le_mul_of_nonneg_right ((pow_le_pow_left₀ (by positivity)
      (le_add_of_nonneg_left zero_le_one) _).trans
        (pow_le_pow_right₀ (le_add_of_nonneg_right (by positivity)) hk)) (by positivity)

#print axioms manyPairFieldPrice
end
end Q484.JointCrystal
