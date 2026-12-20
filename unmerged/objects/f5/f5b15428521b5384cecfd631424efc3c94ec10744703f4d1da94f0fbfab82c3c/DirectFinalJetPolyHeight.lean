import Q484.SignedFull.DirectFinalJetPolynomial
import Q484.Local.JetEnvelope

namespace Q484.Signed.Direct
open Q484.Crystal Q484.Mixed Q484.Local Q484.Readout Q484.PositiveSection MvPolynomial NumberField
noncomputable section
set_option maxHeartbeats 700000
variable {A B Y U F : Type} [Field F]

private theorem specTerm (v : AbsoluteValue F ℝ) (x : A → F) (b : ℝ) (hb : 0 ≤ b)
    (hx : ∀ i, v (x i) ≤ Real.exp b) (m : A ⊕ B →₀ ℕ) (r : B →₀ ℕ) (a : F) :
    v ((aeval (Sum.elim (C ∘ x) (X : B → MvPolynomial B F))
      (monomial m a)).coeff r) ≤ v a * Real.exp (b * (∑ i ∈ m.support, m i : ℕ)) := by
  classical
  let W := Sum.elim (C ∘ x) (X : B → MvPolynomial B F)
  have step (i : A ⊕ B) (P : MvPolynomial B F) (H : ℝ) (h : ∀ j, v (P.coeff j) ≤ H)
      (j : B →₀ ℕ) : v ((W i * P).coeff j) ≤ Real.exp b * H := by
    rcases i with i|i
    · change v ((C (x i) * P).coeff j) ≤ _
      rw [coeff_C_mul,map_mul]
      exact mul_le_mul (hx i) (h j) (v.nonneg _) (Real.exp_pos _).le
    · change v ((X i * P).coeff j) ≤ _
      rw [coeff_X_mul']
      have hH := (v.nonneg _).trans (h j)
      refine le_trans ?_ (le_mul_of_one_le_left hH (Real.one_le_exp hb))
      split
      · exact h _
      · rwa [map_zero]
  have power (i : A ⊕ B) (P : MvPolynomial B F) (H : ℝ) (h : ∀ j, v (P.coeff j) ≤ H)
      (n : ℕ) (j : B →₀ ℕ) :
      v ((W i ^ n * P).coeff j) ≤ Real.exp (b * n) * H := by
    induction n generalizing j with
    | zero => simpa using h j
    | succ n ih =>
      rw [pow_succ',mul_assoc,Nat.cast_succ,mul_add,mul_one,Real.exp_add,
        mul_comm (Real.exp (b * n)),mul_assoc]
      exact step i _ _ ih j
  rw [aeval_monomial]
  change v ((C a * ∏ i ∈ m.support, W i ^ m i).coeff r) ≤ _
  rw [mul_comm]
  suffices ∀ (s : Finset (A ⊕ B)) j, v (((∏ i ∈ s, W i ^ m i) * C a).coeff j) ≤
      v a * Real.exp (b * (∑ i ∈ s, m i : ℕ)) from this _ _
  intro s
  induction s using Finset.induction_on with
  | empty =>
    intro j
    simp only [Finset.prod_empty,one_mul,coeff_C,Finset.sum_empty,Nat.cast_zero,mul_zero,
      Real.exp_zero,mul_one]
    split
    · exact le_rfl
    · rw [map_zero]; exact v.nonneg _
  | @insert i s hi ih =>
    intro j
    rw [Finset.prod_insert hi,mul_assoc,Finset.sum_insert hi,Nat.cast_add,mul_add,Real.exp_add,
      mul_left_comm (v a)]
    exact power i _ _ ih _ j

theorem finalJetSpecialize_height [NumberField F] [Fintype A] [Fintype B]
    (P : U → MvPolynomial (A ⊕ B) F) (x : Y → A → F)
    (d : ℕ) (H G : ℝ) (hd : ∀ u, (P u).totalDegree ≤ d)
    (hc : jointEnvelope (K := F) (fun z => ∃ u a, (P u).coeff a = z) H)
    (hx : jointEnvelope (K := F) (fun z => ∃ y i, x y i = z) G) :
    jointEnvelope (K := F) (fun z => ∃ y u r,
      (aeval (Sum.elim (C ∘ x y) (X : B → MvPolynomial B F)) (P u)).coeff r = z)
      (H + G * d + Real.log (((d : ℝ) + 1) ^ Fintype.card (A ⊕ B))) := by
  classical
  obtain ⟨f,a,hf,ha,cf,ca,cc⟩ := hc
  obtain ⟨g,b,hg,hb,xf,xa,xc⟩ := hx
  let L := ((d : ℝ) + 1) ^ Fintype.card (A ⊕ B)
  have hL : 1 ≤ L := one_le_pow₀ (by simp)
  let term := fun y u r m => (aeval (Sum.elim (C ∘ x y) (X : B → MvPolynomial B F))
    (monomial m ((P u).coeff m))).coeff r
  have bound (v : AbsoluteValue F ℝ) (y : Y) (u : U) (r : B →₀ ℕ) (p q : ℝ)
      (hq : 0 ≤ q) (hv : ∀ i, v (x y i) ≤ Real.exp q)
      (hp : ∀ m, v ((P u).coeff m) ≤ Real.exp p) (m) (hm : m ∈ (P u).support) :
      v (term y u r m) ≤ Real.exp (p + q * d) := by
    rw [Real.exp_add]
    refine (specTerm v (x y) q hq hv m r _).trans (mul_le_mul (hp m) ?_
      (Real.exp_pos _).le (Real.exp_pos _).le)
    exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left
      (Nat.cast_le.mpr ((le_totalDegree hm).trans (hd u))) hq)
  refine ⟨fun v => f v + g v * d, fun v => a v + b v * d + Real.log L,
    fun v => add_nonneg (hf v) (mul_nonneg (hg v) (by positivity)),
    fun v => add_nonneg (add_nonneg (ha v) (mul_nonneg (hb v) (by positivity)))
      (Real.log_nonneg hL), ?_, ?_, ?_⟩
  · rintro v _ ⟨y,u,r,rfl⟩
    rw [(P u).as_sum,map_sum,MvPolynomial.coeff_sum]
    suffices ∀ s : Finset ((A ⊕ B) →₀ ℕ), s ⊆ (P u).support →
        v (∑ m ∈ s, term y u r m) ≤ Real.exp (f v + g v * d) from this _ (Finset.Subset.refl _)
    intro s
    induction s using Finset.induction_on with
    | empty => intro _; simpa using (Real.exp_pos (f v + g v * d)).le
    | @insert m s hm ih =>
      intro hs
      rw [Finset.sum_insert hm]
      exact (map_add_le_max v _ _).trans (max_le
        (bound v.val y u r (f v) (g v) (hg v) (fun i => xf v _ ⟨y,i,rfl⟩)
          (fun j => cf v _ ⟨u,j,rfl⟩) m (hs (Finset.mem_insert_self _ _)))
        (ih (Finset.Subset.trans (Finset.subset_insert _ _) hs)))
  · rintro v _ ⟨y,u,r,rfl⟩
    rw [(P u).as_sum,map_sum,MvPolynomial.coeff_sum,map_sum]
    refine (norm_sum_le _ _).trans ?_
    have hterm (m) (hm : m ∈ (P u).support) :
        ‖v.embedding (term y u r m)‖ ≤ Real.exp (a v + b v * d) := by
      rw [InfinitePlace.norm_embedding_eq]
      apply bound v.val y u r (a v) (b v) (hb v) _ _ m hm
      · intro i
        have hh := xa v _ ⟨y,i,rfl⟩
        rw [InfinitePlace.norm_embedding_eq] at hh
        exact hh
      · intro j
        have hh := ca v _ ⟨u,j,rfl⟩
        rw [InfinitePlace.norm_embedding_eq] at hh
        exact hh
    refine (Finset.sum_le_sum hterm).trans ?_
    rw [Finset.sum_const,nsmul_eq_mul,Real.exp_add _ (Real.log L),Real.exp_log (zero_lt_one.trans_le hL),
      mul_comm (Real.exp _)]
    apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
    unfold L
    exact_mod_cast Q484.Tensor.joint_support_card (P u) (hd u)

  · intro s
    have hcost : coefficientCost s (fun v => f v + g v * d)
        (fun v => a v + b v * d + Real.log L) =
        coefficientCost s f a + coefficientCost s g b * d + Real.log L := by
      have hscale : coefficientCost s (fun v => g v * d) (fun v => b v * d) =
          coefficientCost s g b * d := by
        simp only [coefficientCost, add_mul, Finset.sum_mul, div_mul_eq_mul_div, mul_assoc]
      rw [← hscale, ← coefficientCost_add]
      simp only [coefficientCost, mul_add, Finset.sum_add_distrib, ← Finset.sum_mul,
        infinite_weight_normalized, one_mul, add_assoc]
    rw [hcost]
    exact add_le_add (add_le_add (cc s) (mul_le_mul_of_nonneg_right (xc s) (by positivity))) le_rfl



variable {ι I J₀ C₀ : Type} [NumberField F] [DecidableEq (Col I J₀)] {n : ℕ}
    [Fintype ι] [Fintype I] [Fintype J₀] [Fintype C₀]
    (curve : I → C₀) (u₀ : C₀) (n₀ : ℕ) (row col : J₀ → I)
    (χ q₀ : I → MvPolynomial (FinalParam I J₀ C₀) F)
    (label : ι → I ⊕ Fin 2) (e : Fin n ≃ Col I J₀) (c : ι → F)
    (z : Y → ι × Fin 3 → F) (f : U → MvPolynomial (ι × Fin 3) F)

theorem finalJetPolynomial_height {J d : ℕ} {H G R : ℝ}
    (hd : ∀ u, (f u).totalDegree ≤ d) (hχ : ∀ i, (χ i).totalDegree ≤ 1)
    (hq : ∀ i, (q₀ i).totalDegree ≤ 1)
    (hf : jointEnvelope (K := F) (fun a => ∃ u m,
      (rename (Sum.inl (β := FinalParam I J₀ C₀)) (f u)).coeff m = a) H)
    (hw : jointEnvelope (K := F) (fun a => ∃ i j m,
      (finalJetField curve u₀ n₀ row col χ q₀ label e c i j).coeff m = a) G)
    (hz : jointEnvelope (K := F) (fun a => ∃ y i, z y i = a) R) :
    let V := (ι × Fin 3) ⊕ FinalParam I J₀ C₀
    jointEnvelope (K := F) (fun a => ∃ y u, ∃ k : ↥(discIndices n J), ∃ m,
      (finalJetPolynomial curve u₀ n₀ row col χ q₀ label e c (z y) (f u) k.val).coeff m = a)
      (zeroWordHeight V n J d 4 H G + R * ↑(d + J*4) +
        Real.log (((↑(d + J*4) : ℝ) + 1)^Fintype.card V)) := by
  intro V
  let W := finalJetField curve u₀ n₀ row col χ q₀ label e c
  let q := fun u => rename (Sum.inl (β := FinalParam I J₀ C₀)) (f u)
  obtain ⟨deg,cost⟩ := mixedJetPoly_cost W q J d 4 H G
    (fun u => (totalDegree_rename_le _ _).trans (hd u))
    (finalJetField_degree curve u₀ n₀ row col χ q₀ label e c hχ hq) hf hw
  let P := fun t : U × ↥(discIndices n J) => mixedJetPoly W q t.1 t.2.val
  have h := finalJetSpecialize_height P z (d+J*4) (zeroWordHeight V n J d 4 H G) R
    (fun t => deg t.1 t.2)
    (cost.mono (by rintro _ ⟨⟨u,k⟩,m,rfl⟩; exact ⟨u,k,m,rfl⟩) le_rfl) hz
  exact h.mono (by rintro _ ⟨y,u,k,m,rfl⟩; exact ⟨y,(u,k),m,rfl⟩) le_rfl

#print axioms finalJetPolynomial_height
end
end Q484.Signed.Direct
