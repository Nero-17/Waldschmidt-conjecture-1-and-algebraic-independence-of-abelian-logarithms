import Q484.SignedFull.DirectFinalJetPolynomial
import Q484.SignedFull.DirectFinalJetWordMass
import Q484.SignedFull.DirectFinalJetSpecializeMass

namespace Q484.Signed.Direct
open Q484.Crystal Q484.HeightGrid Q484.Smooth Q484.Mixed Q484.PositiveSection Q484.Readout MvPolynomial
open scoped Classical
noncomputable section
set_option maxHeartbeats 2500000
variable {F A V : Type} [Field F] [CharZero F] {n : ℕ}

theorem finalJetSpecializedWordMass [Fintype (A ⊕ V)] (σ : F →ₐ[ℚ] ℂ)
    (W : Fin n → A ⊕ V → MvPolynomial (A ⊕ V) F)
    (p : MvPolynomial (A ⊕ V) F) (z : A → F) (R B J d e : ℕ) (H G : ℝ)
    (hd : p.totalDegree ≤ d) (he : ∀ i j, (W i j).totalDegree ≤ e)
    (hG : 0 ≤ G) (hp : nodeMass σ 1 p ≤ H) (hw : ∀ i j, nodeMass σ 1 (W i j) ≤ G)
    (hz : ∀ i, ‖σ (z i)‖ ≤ (B:ℝ)) (k : Fin n → ℕ) (hk : (∑ i, k i) ≤ J) :
    nodeMass σ R (aeval (Sum.elim (C ∘ z) (X : V → MvPolynomial V F))
      (mixedJetPoly W (fun _ : Unit => p) () k)) ≤
      (((n:ℝ)+1)*(1+Fintype.card (A ⊕ V) * G * ((d+J*e:ℕ):ℝ)))^J * H *
        ((max R (max B 1):ℕ):ℝ)^(d+J*e) := by
  refine (finalJetSpecialize_nodeMass σ R (max B 1) z
    (fun i => (hz i).trans (Nat.cast_le.mpr (le_max_left _ _))) _).trans ?_
  refine (nodeMass_scale σ _ ((le_max_right B 1).trans (le_max_right R _)) _ (b := d+J*e) ?_).trans
    (mul_le_mul_of_nonneg_right (finalJetWordMass σ W (fun _ : Unit => p) J d e H G
      (fun _ => hd) he hG (fun _ => hp) hw () k hk) (by positivity))
  have step (r : ℕ) (a : Fin r → Fin n) :
      (wordDeriv (fun i q => ∑ j, W i j * pderiv j q) a p).totalDegree ≤ d + r*e := by
    induction r with
    | zero => simpa [wordDeriv] using hd
    | succ r ih =>
      have ht := ih (Fin.init a)
      rw [← Fin.snoc_init_self a, wordDeriv_snoc]
      apply totalDegree_finsetSum_le
      intro j _
      refine (totalDegree_mul _ _).trans ((Nat.add_le_add (he _ j)
        ((flowDegree_partial _ _).trans ht)).trans ?_)
      rw [Nat.succ_mul]
      omega
  unfold mixedJetPoly zeroWordSum wordCoefficient
  apply totalDegree_finsetSum_le
  intro a _
  split
  · refine (totalDegree_mul _ _).trans ?_
    rw [totalDegree_C,zero_add]
    exact (step _ a).trans (Nat.add_le_add_left (Nat.mul_le_mul_right e hk) d)
  · simp

theorem finalJetPolynomialMass {ι I J₀ C₀ : Type} [DecidableEq (Col I J₀)]
    [Fintype ι] [Fintype I] [Fintype J₀] [Fintype C₀]
    (σ : F →ₐ[ℚ] ℂ) (curve : I → C₀) (u₀ : C₀) (n₀ : ℕ) (row col : J₀ → I)
    (χ q₀ : I → MvPolynomial (FinalParam I J₀ C₀) F)
    (label : ι → I ⊕ Fin 2) (e : Fin n ≃ Col I J₀) (c : ι → F)
    (z : ι × Fin 3 → F) (f : MvPolynomial (ι × Fin 3) F)
    (R B J d : ℕ) (H G : ℝ)
    (hd : f.totalDegree ≤ d) (hχ : ∀ i, (χ i).totalDegree ≤ 1)
    (hq : ∀ i, (q₀ i).totalDegree ≤ 1) (hG : 0 ≤ G)
    (hp : nodeMass σ 1 (rename (Sum.inl (β := FinalParam I J₀ C₀)) f) ≤ H)
    (hw : ∀ i j, nodeMass σ 1 (finalJetField curve u₀ n₀ row col χ q₀ label e c i j) ≤ G)
    (hz : ∀ i, ‖σ (z i)‖ ≤ (B:ℝ)) (k : Fin n → ℕ) (hk : (∑ i, k i) ≤ J) :
    nodeMass σ R (finalJetPolynomial curve u₀ n₀ row col χ q₀ label e c z f k) ≤
      (((n:ℝ)+1)*(1+Fintype.card ((ι × Fin 3) ⊕ FinalParam I J₀ C₀) * G * ((d+J*4:ℕ):ℝ)))^J * H *
        ((max R (max B 1):ℕ):ℝ)^(d+J*4) :=
  finalJetSpecializedWordMass σ (finalJetField curve u₀ n₀ row col χ q₀ label e c)
    (rename Sum.inl f) z R B J d 4 H G ((totalDegree_rename_le _ _).trans hd)
    (finalJetField_degree curve u₀ n₀ row col χ q₀ label e c hχ hq) hG hp hw hz k hk

#print axioms finalJetPolynomialMass
end
end Q484.Signed.Direct
