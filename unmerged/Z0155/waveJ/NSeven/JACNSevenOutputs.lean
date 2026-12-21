import JABNSevenOutputs
namespace Q484.AddGauss
theorem jacNSeven_decode_multiples {V G : Type*} [NormedAddCommGroup V]
    [IsUltrametricDist V] [AddCommGroup G] (F : V → V → V) (e : V → V)
    (decode : V → G) (s : ℝ) (he : e 0 = 0) (hd : decode 0 = 0)
    (law : ∀ x y, ‖x‖ ≤ s → ‖y‖ ≤ s → e (x+y) = F (e x) (e y))
    (add : ∀ x y, ‖x‖ ≤ s → ‖y‖ ≤ s →
      decode (F (e x) (e y)) = decode (e x) + decode (e y))
    (x : V) (hx : ‖x‖ ≤ s) :
    (∀ k : ℤ, ‖k • x‖ ≤ s ∧ decode (e (k • x)) = k • decode (e x)) ∧
    decode (e (-x)) = -decode (e x) ∧
    ∀ (T : G) (N : ℕ), N • T = 0 → ∀ k : ℤ,
      N • (T + decode (e (k • x))) = k • (N • decode (e x)) := by
  have neg : decode (e (-x)) = -decode (e x) := by
    have hn : ‖-x‖ ≤ s := by simpa using hx
    have hz : decode (e (-x)) + decode (e x) = 0 := by
      rw [← add _ _ hn hx, ← law _ _ hn hx, neg_add_cancel, he, hd]
    exact add_right_cancel (hz.trans (neg_add_cancel (decode (e x))).symm)
  have nat (y : V) (hy : ‖y‖ ≤ s) (n : ℕ) :
      decode (e (n • y)) = n • decode (e y) := by
    induction n with
    | zero => simp [he,hd]
    | succ n ih =>
      have hn := ((jabNSeven_ball_multiples F e s he law y hy).1 n).1
      rw [succ_nsmul, law _ _ hn hy, add _ _ hn hy, ih, succ_nsmul]
  have ints (k : ℤ) : ‖k • x‖ ≤ s ∧ decode (e (k • x)) = k • decode (e x) := by
    refine ⟨((jabNSeven_ball_multiples F e s he law x hx).2.1 k).1,?_⟩
    cases k with
    | ofNat n => simpa using nat x hx n
    | negSucc n =>
      have hn : ‖-x‖ ≤ s := by simpa using hx
      rw [show Int.negSucc n = -((↑(n+1 : ℕ)) : ℤ) by omega]
      simp only [neg_smul, natCast_zsmul, ← smul_neg]
      rw [nat (-x) hn (n+1), neg]
  refine ⟨ints,neg,?_⟩
  intro T N hT k
  rw [smul_add, hT, zero_add, (ints k).2]
  exact smul_comm N k (decode (e x))
end Q484.AddGauss
