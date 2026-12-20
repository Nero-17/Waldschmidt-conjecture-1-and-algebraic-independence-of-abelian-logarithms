import Q484.HeightFull.ChosenPsiBounds
namespace Q484.HeightGrid
open Q484.Crystal Q484.Readout Q484.PositiveSection Q484.Smooth MvPolynomial
open scoped Classical
variable {F K V : Type} [Field F] [NormedField K] [IsUltrametricDist K]
set_option maxHeartbeats 2400000

theorem markedCoeffMul (σ : F →+* K) (f g : MvPolynomial V F)
    {A B : ℝ} (ha : 0 ≤ A) (hb : 0 ≤ B)
    (hf : ∀ m, ‖σ (f.coeff m)‖ ≤ A) (hg : ∀ m, ‖σ (g.coeff m)‖ ≤ B)
    (m : V →₀ ℕ) : ‖σ ((f*g).coeff m)‖ ≤ A*B := by
  rw [f.as_sum,Finset.sum_mul,coeff_sum,map_sum]
  apply IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (mul_nonneg ha hb)
  intro i _
  rw [coeff_monomial_mul']
  split
  · rw [map_mul,norm_mul]
    exact mul_le_mul (hf _) (hg _) (norm_nonneg _) ha
  · rw [map_zero,norm_zero]; positivity

theorem markedCoeffProd (σ : F →+* K) {n : ℕ} (f : Fin n → MvPolynomial V F)
    {A : ℝ} (ha : 0 ≤ A) (hf : ∀ i m, ‖σ ((f i).coeff m)‖ ≤ A)
    (m : V →₀ ℕ) : ‖σ ((∏ i, f i).coeff m)‖ ≤ A^n := by
  induction n generalizing m with
  | zero =>
    rw [Fin.prod_univ_zero,pow_zero,coeff_one]
    split <;> simp
  | succ n ih =>
    rw [Fin.prod_univ_succ,pow_succ']
    exact markedCoeffMul σ _ _ ha (pow_nonneg ha _) (hf 0)
      (ih _ (fun i => hf i.succ)) m

variable {A I J T : Type} [Fintype A] {d : ℕ} [Fintype J] [DecidableEq J]
    [Fintype (Col I J)] [DecidableEq (Col I J)]
    (e : Fin d ≃ Col I J) (row col : J → I) (W : Col I J → A → MvPolynomial A F)

theorem markedJetCoeff (σ : F →+* K) (q : MvPolynomial A F) (x : A → F)
    (k : Fin d → ℕ) {H : ℝ} (hH : 0 ≤ H)
    (hw : ∀ b : Fin (∑ i,k i) → Fin d, ‖σ ((((∑ i,k i).factorial : F)⁻¹) *
      eval x (wordDeriv (fun i p => ∑ j, W (e i) j * pderiv j p) b q))‖ ≤ H)
    (m : MarkParam I J →₀ ℕ) :
    ‖σ ((chosenMarkedJet e row col W q x k).coeff m)‖ ≤ H := by
  have ht (i j : Col I J) (a) : ‖σ ((chosenTransportMatrix row col F i j).coeff a)‖ ≤ 1 := by
    rcases chosenTransportEntry (F:=F) row col i j with h|h|⟨t,h|h⟩ <;>
      rw [h] <;> simp [coeff_one,coeff_X] <;> split <;> simp
  rw [chosenMarkedJet_expand,wordCoefficient,coeff_sum,map_sum]
  apply IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg hH
  intro a _
  split
  · rw [coeff_sum,map_sum]
    apply IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg hH
    intro b _
    rw [mul_comm,coeff_C_mul,map_mul,norm_mul]
    refine (mul_le_mul (hw b) (markedCoeffProd σ _ zero_le_one (fun i => ht _ _) m)
      (norm_nonneg _) hH).trans ?_
    simp
  · simpa using hH

theorem markedPsiCoeff (σ : F →+* K) (x : A → F) (terms : ℕ → Finset T)
    (q : ℕ → T → MvPolynomial A F) (index : ∀ h, T → Fin h → MarkParam I J) (c : I → F)
    (cut : ℕ) (k : Fin d → ℕ) {H B : ℝ} (hH : 0 ≤ H) (hB : 1 ≤ B) (hc : ∀ i, ‖σ (c i)‖ ≤ B)
    (hw : ∀ h ≤ cut, ∀ t ∈ terms h, ∀ b : Fin (∑ i,k i) → Fin d, ‖σ ((((∑ i,k i).factorial : F)⁻¹) *
      eval x (wordDeriv (fun i p => ∑ j, W (e i) j * pderiv j p) b (q h t)))‖ ≤ H)
    (m : MarkParam I J →₀ ℕ) :
    ‖σ ((jetCut ((chosenPsiSeries e row col W x terms q index k).layer c) cut).coeff m)‖ ≤ H * B^cut := by
  have hB0 := zero_le_one.trans hB
  have hs (i : MarkParam I J) (a) : ‖σ ((smallCoordinate c i).coeff a)‖ ≤ B := by
    cases i with
    | inl j =>
      rw [smallCoordinate,coeff_X]
      split <;> simp [hB,hB0]
    | inr j =>
      rw [smallCoordinate,coeff_C]
      split <;> simp [hc,hB0]
  simp only [jetCut,MarkSeries.layer,markedLayer,chosenPsiSeries,coeff_sum,map_sum]
  apply IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by positivity)
  intro n hn
  have h := Nat.le_of_lt_succ (Finset.mem_range.mp hn)
  apply IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by positivity)
  intro t ht
  exact (markedCoeffMul σ _ _ hH (pow_nonneg hB0 n)
    (markedJetCoeff e row col W σ (q n t) x k hH (hw n h t ht))
    (markedCoeffProd σ _ hB0 (fun i => hs _)) m).trans
    (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hB h) hH)
#print axioms markedPsiCoeff
end Q484.HeightGrid
