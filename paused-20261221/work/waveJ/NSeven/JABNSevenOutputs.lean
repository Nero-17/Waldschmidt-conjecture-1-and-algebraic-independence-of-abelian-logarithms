import JAANSevenOutputs
open Filter Topology
namespace Q484.AddGauss
theorem jabNSeven_ball_multiples {V : Type*} [NormedAddCommGroup V] [IsUltrametricDist V]
    (F : V → V → V) (e : V → V) (s : ℝ) (he : e 0 = 0)
    (law : ∀ x y, ‖x‖ ≤ s → ‖y‖ ≤ s → e (x+y) = F (e x) (e y))
    (x : V) (hx : ‖x‖ ≤ s) :
    (∀ n : ℕ, ‖n • x‖ ≤ s ∧ e (n • x) = n7_recursive_multiple F (e x) n) ∧
    (∀ k : ℤ, ‖k • x‖ ≤ s ∧ e (k • x) =
      n7_recursive_multiple F (e (if k < 0 then -x else x)) k.natAbs) ∧
    F (e x) (e (-x)) = 0 ∧ F (e (-x)) (e x) = 0 := by
  have aux (y : V) (hy : ‖y‖ ≤ s) (n : ℕ) :
      ‖n • y‖ ≤ s ∧ e (n • y) = n7_recursive_multiple F (e y) n := by
    induction n with
    | zero =>
      rw [zero_smul, norm_zero, he, n7_recursive_multiple]
      exact ⟨(norm_nonneg _).trans hy,rfl⟩
    | succ n ih =>
      rw [succ_nsmul, n7_recursive_multiple, law _ _ ih.1 hy, ih.2]
      exact ⟨(IsUltrametricDist.norm_add_le_max _ _).trans (max_le ih.1 hy),rfl⟩
  have hn : ‖-x‖ ≤ s := by simpa using hx
  refine ⟨aux x hx,?_,?_,?_⟩
  · intro k
    cases k with
    | ofNat n =>
      rw [if_neg (show ¬ Int.ofNat n < 0 from not_lt_of_ge (Int.natCast_nonneg n))]
      change ‖(n : ℤ) • x‖ ≤ s ∧ e ((n : ℤ) • x) = n7_recursive_multiple F (e x) n
      rw [natCast_zsmul]
      exact aux x hx n
    | negSucc n =>
      rw [if_pos (show Int.negSucc n < 0 by omega)]
      have hm : Int.negSucc n • x = (n+1) • (-x) := by
        rw [show Int.negSucc n = -((↑(n+1 : ℕ)) : ℤ) by omega, neg_smul, natCast_zsmul, smul_neg]
      rw [hm]
      exact aux (-x) hn (n+1)
  · rw [← law _ _ hx hn, add_neg_cancel, he]
  · rw [← law _ _ hn hx, neg_add_cancel, he]

theorem jabNSeven_inverse_multiples {V : Type*} [NormedAddCommGroup V] [IsUltrametricDist V]
    (F : V → V → V) (g e : V → V) (r : ℝ) (hr : 0 < r)
    (closed : ∀ x y, ‖x‖ ≤ r → ‖y‖ ≤ r → ‖F x y‖ ≤ r)
    (hg : g 0 = 0) (law : ∀ x y, ‖x‖ ≤ r → ‖y‖ ≤ r → g (F x y) = g x + g y)
    (iso : ∀ x y, ‖x‖ ≤ r → ‖y‖ ≤ r → ‖g x - g y‖ = ‖x - y‖)
    (he : ContinuousAt e 0) (left : ∀ᶠ x in 𝓝 (0 : V), e (g x) = x)
    (right : ∀ᶠ x in 𝓝 (0 : V), g (e x) = x) :
    ∃ s : ℝ, 0 < s ∧ s < r ∧ ∀ x, ‖x‖ ≤ s →
      (∀ n : ℕ, ‖n • x‖ ≤ s ∧ e (n • x) = n7_recursive_multiple F (e x) n) ∧
      (∀ k : ℤ, ‖k • x‖ ≤ s ∧ e (k • x) =
        n7_recursive_multiple F (e (if k < 0 then -x else x)) k.natAbs) ∧
      F (e x) (e (-x)) = 0 ∧ F (e (-x)) (e x) = 0 := by
  obtain ⟨h0,s,hs,hsr,H⟩ := jaaNSeven_inverse_ball F g e r hr closed hg law iso he left right
  exact ⟨s,hs,hsr,jabNSeven_ball_multiples F e s h0 (fun x y hx hy => (H x y hx hy).1)⟩
end Q484.AddGauss
