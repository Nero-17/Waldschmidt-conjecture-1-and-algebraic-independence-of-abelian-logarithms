import Q484.SingleCrystal.RawReceive
namespace Q484.SingleCrystal
open Q484.Tensor Q484.Criterion Q484.Smooth Q484.Spectral MvPolynomial
open scoped Classical
set_option maxHeartbeats 2200000
variable {V X F Z W Y : Type} [Field F] [CharZero F] [Fintype X] [DecidableEq X]
variable {R : Type} (letters : Z → Matrix X X (MvPolynomial V F))
    (raw : Z → Matrix X X F) (digits : R → ℕ → List Z)
    (weights : R → ℕ → F) (corr : R → Matrix X X F) (T : Finset ℕ)
    (words : W → List R) (out : Matrix Y X F) (input : Matrix X Y F)

theorem rawReceive {K : Type} [NormedField K] [IsUltrametricDist K] (σ : F →+* K) (x : V → K)
    {p n : ℕ} {H D δ : ℝ} (hH : 1 ≤ H) (hD : 1 ≤ D) (hd : 0 ≤ δ)
    (hdig : ∀ r j, j ∈ T → (digits r j).length ≤ p) (hl : ∀ w, (words w).length ≤ n)
    (hw : ∀ r j, j ∈ T → ‖σ (weights r j)‖ ≤ H)
    (hc : ∀ r i j, ‖σ (corr r i j)‖ ≤ H * D^(p+1))
    (ho : ∀ i j, ‖σ (out i j)‖ ≤ H * D^(p+1))
    (hi : ∀ i j, ‖σ (input i j)‖ ≤ H * D^(p+1))

    (hraw : ∀ z i j, ‖σ (raw z i j)‖ ≤ D)
    {receiving : Prop}
    (hop : receiving → ∀ z i j, localPair D δ (σ (raw z i j)) (eval x (MvPolynomial.map σ (letters z i j))))
    (a : F) (P : ℝ) (ha : receiving → ‖1 - σ a‖ ≤ (2:ℝ)^(-30*P))
    (herr : H*(δ*D^p) ≤ (2:ℝ)^(-30*P) * (H*D^(p+1)))
    (i : W × Y) (j : Y) :
    let B := H * D^(p+1)
    ‖σ (sliceMatrix (rawOps raw digits weights corr T) words out input i j)‖ ≤ B^(n+2) ∧
    (receiving →
      ‖σ (sliceMatrix (rawOps raw digits weights corr T) words out input i j) -
        eval x (MvPolynomial.map σ ((C a : MvPolynomial V F) *
          sliceMatrix (rawPoly letters digits weights corr T) words (out.map C) (input.map C) i j))‖ ≤
      (2:ℝ)^(-30*P)*B^(n+2)) := by
  intro B
  constructor
  · have hconst (z : Z) (l k : X) : localPair D δ (σ (raw z l k))
        (eval x (MvPolynomial.map σ (C (raw z l k) : MvPolynomial V F))) := by
      simp only [MvPolynomial.map_C,eval_C,localPair,sub_self,norm_zero]
      exact ⟨hraw _ _ _,hraw _ _ _,hd⟩
    exact (rawSlice (fun z => (raw z).map C) raw digits weights corr T words out input
      σ x hH hD hd hdig hl hw hc ho hi hconst i j).1
  · intro h
    have hp := rawSlice letters raw digits weights corr T words out input σ x hH hD hd
      hdig hl hw hc ho hi (hop h) i j
    dsimp only at hp
    rw [map_mul,MvPolynomial.map_C,map_mul,eval_C]
    let y := eval x (MvPolynomial.map σ
      (sliceMatrix (rawPoly letters digits weights corr T) words (out.map C) (input.map C) i j))
    rw [show σ a * y = y - (1-σ a)*y by ring,sub_sub_eq_add_sub]
    rw [add_sub_right_comm]
    refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ ?_)
    · refine hp.2.2.trans ((mul_le_mul_of_nonneg_right herr (by positivity)).trans_eq ?_)
      rw [mul_assoc,← pow_succ']
    · rw [norm_mul]
      exact mul_le_mul (ha h) hp.2.1 (norm_nonneg _) (by positivity)
#print axioms rawReceive
end Q484.SingleCrystal
