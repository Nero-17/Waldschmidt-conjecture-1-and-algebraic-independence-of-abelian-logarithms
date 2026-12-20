import Q484.MixedFull.JetPolynomialCost
import Q484.Local.Factorial
namespace Q484.Mixed
open Q484.Local Q484.PositiveSection Q484.Readout Q484.Smooth MvPolynomial
open scoped Classical
set_option maxHeartbeats 4000000
variable {F I U : Type} [Field F] {l : ℕ}

private theorem recvJetSumBound {A : Type*} (v : AbsoluteValue F ℝ) (hv : IsNonarchimedean v) (s : Finset A) (f : A → F)
    {B : ℝ} (hb : 0 ≤ B) (hf : ∀ i, v (f i) ≤ B) : v (∑ i ∈ s, f i) ≤ B := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hb
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact (hv _ _).trans (max_le (hf i) ih)

private theorem recvJetPartial (v : AbsoluteValue F ℝ) (hv : IsNonarchimedean v) (p : MvPolynomial I F)
    (A : ℝ) (h : ∀ m, v (p.coeff m) ≤ Real.exp A) (j : I) (m : I →₀ ℕ) :
    v ((pderiv j p).coeff m) ≤ Real.exp A := by
  classical
  conv_lhs => rw [p.as_sum, map_sum, coeff_sum]
  refine recvJetSumBound v hv _ _ (Real.exp_pos _).le ?_
  intro n
  rw [pderiv_monomial, coeff_monomial]
  split
  · have hn : v ((n j : ℕ) : F) ≤ 1 :=
      (show IsNonarchimedean v from fun x y => hv x y).apply_natCast_le_one
        (by simp) (map_one v)
    rw [map_mul]
    simpa only [mul_comm] using
      (mul_le_of_le_one_right (NonnegHomClass.apply_nonneg v (p.coeff n)) hn).trans (h n)
  · rw [map_zero]
    exact (Real.exp_pos _).le

variable [Fintype I]

private theorem recvJetFlowFinite (v : AbsoluteValue F ℝ) (hv : IsNonarchimedean v) (W : I → MvPolynomial I F)
    (p : MvPolynomial I F) (A B : ℝ)
    (hp : ∀ m, v (p.coeff m) ≤ Real.exp A)
    (hw : ∀ j m, v ((W j).coeff m) ≤ Real.exp B) (m : I →₀ ℕ) :
    v ((∑ j, W j * pderiv j p).coeff m) ≤ Real.exp (A + B) := by
  classical
  rw [coeff_sum]
  refine recvJetSumBound v hv _ _ (Real.exp_pos _).le ?_
  intro j
  conv_lhs => rw [MvPolynomial.as_sum (W j), Finset.sum_mul, coeff_sum]
  refine recvJetSumBound v hv _ _ (Real.exp_pos _).le ?_
  intro n
  rw [coeff_monomial_mul']
  split
  · rw [map_mul, add_comm A, Real.exp_add]
    exact mul_le_mul (hw j n) (recvJetPartial v hv p A hp j _)
      (NonnegHomClass.apply_nonneg v _) (Real.exp_pos _).le
  · rw [map_zero]
    exact (Real.exp_pos _).le

omit [Fintype I] in
private theorem recvJetEvalExp (v : AbsoluteValue F ℝ) (p : MvPolynomial I F) (x : I → F)
    (d : ℕ) (c b : ℝ) (hc : 0 ≤ c) (hb : 0 ≤ b)
    (hx : ∀ i, v (x i) ≤ Real.exp b) (hd : p.totalDegree ≤ d)
    (h : ((∀ u w, v (u + w) ≤ max (v u) (v w)) ∧
       ∀ a ∈ p.support, v (p.coeff a) ≤ Real.exp c) ∨
       (∑ a ∈ p.support, v (p.coeff a)) ≤ Real.exp c) :
    v (eval x p) ≤ Real.exp (c + b * d) := by
  have h2 := Real.log_pos (by norm_num : (1 : ℝ) < 2)
  have exp2 (y : ℝ) : (2 : ℝ) ^ (y / Real.log 2) = Real.exp y := by
    rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2), mul_div_cancel₀ _ h2.ne']
  have H := chart_polynomial_bits v p x d (c / Real.log 2) (b / Real.log 2)
    (div_nonneg hc h2.le) (div_nonneg hb h2.le)
    (by rw [exp2]; exact hx) (fun a ha => (le_totalDegree ha).trans hd)
    (by rw [exp2]; exact h)
  rw [← exp2, add_div, mul_div_right_comm]
  exact H.2


theorem jetReceiveValue {L : Type} [NontriviallyNormedField L] [IsUltrametricDist L]
    (p : ℕ) [Fact p.Prime] [NormedAlgebra ℚ_[p] L] (σ : F →+* L)
    (W : Fin l → I → MvPolynomial I F) (q : U → MvPolynomial I F) (x : I → F)
    (J d e : ℕ) (H G B : ℝ) (hH : 0 ≤ H) (hG : 0 ≤ G) (hB : 0 ≤ B)
    (hd : ∀ u, (q u).totalDegree ≤ d) (he : ∀ i j, (W i j).totalDegree ≤ e)
    (hq : ∀ u m, ‖σ ((q u).coeff m)‖ ≤ Real.exp H)
    (hw : ∀ i j m, ‖σ ((W i j).coeff m)‖ ≤ Real.exp G)
    (hx : ∀ i, ‖σ (x i)‖ ≤ Real.exp B)
    (u : U) (k : Fin l → ℕ) (hk : ∑ i, k i ≤ J) :
    ‖σ (eval x (mixedJetPoly W q u k))‖ ≤
      Real.exp (H + d * B + J * (G + e * B + Real.log p)) := by
  let v : AbsoluteValue F ℝ := {
    toFun := fun z => ‖σ z‖
    map_mul' := fun x y => by simp [norm_mul]
    nonneg' := fun _ => norm_nonneg _
    eq_zero' := fun z => by simp
    add_le' := fun x y => by rw [map_add]; exact norm_add_le _ _ }
  have hv : IsNonarchimedean v := by
    intro x y
    change ‖σ (x+y)‖ ≤ max ‖σ x‖ ‖σ y‖
    rw [map_add]
    exact IsUltrametricDist.norm_add_le_max _ _
  let P := fun (n : ℕ) (w : Fin n → Fin l) (u : U) =>
    wordDeriv (fun i p => ∑ j, W i j * pderiv j p) w (q u)
  have step (n : ℕ) (w : Fin (n+1) → Fin l) (u : U) :
      P (n+1) w u = ∑ j, W (w (Fin.last n)) j * pderiv j (P n (Fin.init w) u) := by
    unfold P
    conv_lhs => rw [← Fin.snoc_init_self w, wordDeriv_snoc]
  have deg (n : ℕ) (w : Fin n → Fin l) (u : U) : (P n w u).totalDegree ≤ d + n * e := by
    induction n with
    | zero => simpa only [P, wordDeriv, Nat.zero_mul, Nat.add_zero] using hd u
    | succ n ih =>
      rw [step]
      apply totalDegree_finsetSum_le
      intro j _
      refine (totalDegree_mul _ _).trans ((Nat.add_le_add (he _ _)
        ((flowDegree_partial _ _).trans (ih (Fin.init w)))).trans ?_)
      rw [Nat.succ_mul]
      omega
  have size (n : ℕ) (w : Fin n → Fin l) (u : U) (m : I →₀ ℕ) :
      v ((P n w u).coeff m) ≤ Real.exp (H + n * G) := by
    induction n generalizing m with
    | zero => simpa only [P,wordDeriv,Nat.cast_zero,zero_mul,add_zero] using (show v ((q u).coeff m) ≤ Real.exp H from hq u m)
    | succ n ih =>
      rw [step, Nat.cast_succ, add_mul, one_mul, ← add_assoc]
      exact recvJetFlowFinite v hv _ _ _ _ (ih (Fin.init w)) (hw _) _
  change v (eval x (zeroWordSum P u k)) ≤ _
  rw [zeroWordSum_eval]
  unfold wordCoefficient
  apply recvJetSumBound v hv _ _ (Real.exp_pos _).le
  intro w
  split
  · let n := ∑ i, k i
    have hval := recvJetEvalExp v (P n w u) x (d+n*e) (H+n*G) B
      (by positivity) hB hx (deg n w u) (.inl ⟨hv,fun m _ => size n w u m⟩)
    have hp : (1:ℝ) ≤ p := by exact_mod_cast (Fact.out : p.Prime).one_le
    have hfac : v ((n.factorial : F)⁻¹) ≤ Real.exp (n * Real.log p) := by
      change ‖σ _‖ ≤ _
      rw [map_inv₀,map_natCast,Real.exp_nat_mul,Real.exp_log (by linarith : (0:ℝ)<p)]
      exact local_inverse_factorial_le p L n
    change v (eval x (P n w u) / (n.factorial : F)) ≤ _
    rw [div_eq_mul_inv,map_mul]
    refine (mul_le_mul hval hfac (v.nonneg _) (Real.exp_pos _).le).trans ?_
    rw [← Real.exp_add]
    apply Real.exp_le_exp.mpr
    push_cast
    have hlog := Real.log_nonneg hp
    have hle : (n : ℝ) ≤ J := by exact_mod_cast hk
    calc
      _ = H + d * B + n * (G + e * B + Real.log p) := by ring
      _ ≤ _ := by gcongr
  · rw [map_zero]
    exact (Real.exp_pos _).le

#print axioms jetReceiveValue
end Q484.Mixed
