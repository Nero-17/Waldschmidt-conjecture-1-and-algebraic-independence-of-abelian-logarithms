import Q484.Criterion.RegisterModel
namespace Q484.JointCrystal
open Q484.Criterion Q484.Tensor Q484.Smooth Q484.Spectral Q484.Compression
theorem many_register_exact {Core Rep : Type} [Fintype Core] [DecidableEq Core]
    [Fintype Rep] [DecidableEq Rep] {H m N s copies digits width : ℕ}
    {entryBound budget tolerance : ℝ} {sample : Matrix (sliceWords m s × sliceEndpoint H m N s) (sliceEndpoint H m N s) ℂ}
    (hm : RegisterModel Core Rep H m N s copies digits width entryBound budget tolerance sample) :
    ∃ Y : Matrix (sliceWords m s × sliceEndpoint H m N s) (sliceEndpoint H m N s) ℂ,
      (∀ i j, ‖sample i j - Y i j‖ ≤ tolerance) ∧
      RegisterModel Core Rep H m N s copies digits width entryBound budget 0 Y := by
  obtain ⟨b,c,r,l,Y,hb,hc,hn,hr,hl,he,h⟩ := hm
  exact ⟨Y,he,b,c,r,l,Y,hb,hc,hn,hr,hl,by simp,h⟩

theorem many_product_perturb {I : Type} (s : Finset I) (x y : I → ℂ)
    {B ε : ℝ} (hB : 1 ≤ B) (hε : 0 ≤ ε)
    (hx : ∀ i, ‖x i‖ ≤ B) (hy : ∀ i, ‖y i‖ ≤ B)
    (he : ∀ i, ‖x i - y i‖ ≤ ε) :
    ‖(∏ i ∈ s, x i) - ∏ i ∈ s, y i‖ ≤ s.card * ε * B ^ s.card := by
  classical
  have hb : 0 ≤ B := zero_le_one.trans hB
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.prod_insert hi, Finset.card_insert_of_notMem hi,
      Nat.cast_add, Nat.cast_one, pow_succ]
    have hy' : ‖∏ j ∈ s, y j‖ ≤ B ^ s.card := by
      rw [norm_prod]
      exact (Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) (fun j _ => hy j)).trans_eq
        (Finset.prod_const _)
    rw [show x i * (∏ j ∈ s, x j) - y i * (∏ j ∈ s, y j) =
      x i * ((∏ j ∈ s, x j) - ∏ j ∈ s, y j) + (x i - y i) * (∏ j ∈ s, y j) by ring]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul,norm_mul]
    refine (add_le_add (mul_le_mul (hx i) ih (norm_nonneg _) hb)
      (mul_le_mul (he i) hy' (norm_nonneg _) hε)).trans ?_
    nlinarith only [mul_le_mul_of_nonneg_left hB (show 0 ≤ ε * B ^ s.card by positivity)]
end Q484.JointCrystal




namespace Q484.JointCrystal
theorem many_weighted_perturb {L I : Type} [Fintype L] {t : ℕ}
    (c : L → ℂ) (x y : L → I → ℂ) {B ε C : ℝ} (hB : 1 ≤ B) (hε : 0 ≤ ε)
    (hc : ∀ j, ‖c j‖ ≤ C) (hx : ∀ j i, ‖x j i‖ + ε ≤ B)
    (he : ∀ j i, ‖x j i - y j i‖ ≤ ε) (u : Fin t → I) :
    ‖(∑ j, c j * ∏ i, x j (u i)) - ∑ j, c j * ∏ i, y j (u i)‖ ≤
      Fintype.card L * (C * (t * ε * B ^ t)) := by
  rw [← Finset.sum_sub_distrib]
  refine (norm_sum_le _ _).trans ?_
  have bound (j : L) : ‖c j * (∏ i, x j (u i)) - c j * ∏ i, y j (u i)‖ ≤
      C * (t * ε * B ^ t) := by
    rw [← mul_sub,norm_mul]
    refine mul_le_mul (hc j) ?_ (norm_nonneg _) ((norm_nonneg _).trans (hc j))
    have hy (i : I) : ‖y j i‖ ≤ B := by
      have h := norm_sub_le (x j i) (x j i - y j i)
      rw [sub_sub_cancel] at h
      exact h.trans ((add_le_add le_rfl (he j i)).trans (hx j i))
    simpa using many_product_perturb Finset.univ (fun i => x j (u i)) (fun i => y j (u i))
      hB hε (fun i => (le_add_of_nonneg_right hε).trans (hx j (u i)))
      (fun i => hy (u i)) (fun i => he j (u i))
  simpa using (Finset.sum_le_sum (s := Finset.univ) (fun j _ => bound j))
end Q484.JointCrystal
