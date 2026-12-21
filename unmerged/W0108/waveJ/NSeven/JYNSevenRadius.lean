import JXNSevenRadius
import JTNSevenRadius

namespace Q484.AddGauss
variable {V : Type*} [NormedAddCommGroup V] [IsUltrametricDist V]

theorem jyNSeven_multiple_pair (F : V → V → V) (C r : ℝ)
    (hC : 0 ≤ C) (hs : C * r ≤ 1) (h0 : F 0 0 = 0)
    (hF : ∀ a b x y, ‖a‖ ≤ r → ‖b‖ ≤ r → ‖x‖ ≤ r → ‖y‖ ≤ r →
      ‖(F a x - (a + x)) - (F b y - (b + y))‖ ≤
        C * max (max ‖a‖ ‖x‖) (max ‖b‖ ‖y‖) * max ‖a - b‖ ‖x - y‖)
    {x y : V} (hx : ‖x‖ ≤ r) (hy : ‖y‖ ≤ r) (n : ℕ) :
    ‖n7_recursive_multiple F x n‖ ≤ ‖x‖ ∧
    ‖n7_recursive_multiple F y n‖ ≤ ‖y‖ ∧
    ‖n7_recursive_multiple F x n - n7_recursive_multiple F y n‖ ≤ ‖x - y‖ ∧
    ‖(n7_recursive_multiple F x n - n • x) - (n7_recursive_multiple F y n - n • y)‖ ≤
      C * max ‖x‖ ‖y‖ * ‖x - y‖ := by
  have hz : ‖(0 : V)‖ ≤ r := by rw [norm_zero]; exact (norm_nonneg x).trans hx
  have hquad (u v : V) (hu : ‖u‖ ≤ r) (hv : ‖v‖ ≤ r) :
      ‖F u v - (u + v)‖ ≤ C * (max ‖u‖ ‖v‖) ^ 2 := by
    have hm : 0 ≤ max ‖u‖ ‖v‖ := (norm_nonneg u).trans (le_max_left _ _)
    simpa [h0, max_eq_left hm, sq, mul_assoc] using hF u 0 v 0 hu hz hv hz
  have closed (z : V) (h : ‖z‖ ≤ r) (k : ℕ) :=
    (n7_multiple_error F C r hC hquad z h
      ((mul_le_mul_of_nonneg_left h hC).trans hs) k).1
  induction n with
  | zero =>
    refine ⟨closed x hx 0, closed y hy 0, ?_, ?_⟩
    · simpa [n7_recursive_multiple] using norm_nonneg (x - y)
    · simp only [n7_recursive_multiple, zero_smul, sub_zero, norm_zero]
      exact mul_nonneg (mul_nonneg hC ((norm_nonneg x).trans (le_max_left _ _)))
        (norm_nonneg _)
  | succ n ih =>
    let a := n7_recursive_multiple F x n
    let b := n7_recursive_multiple F y n
    have ha : ‖a‖ ≤ ‖x‖ := ih.1
    have hb : ‖b‖ ≤ ‖y‖ := ih.2.1
    have hd : ‖a - b‖ ≤ ‖x - y‖ := ih.2.2.1
    have he := hF a b x y (ha.trans hx) (hb.trans hy) hx hy
    rw [max_eq_right ha, max_eq_right hb, max_eq_right hd] at he
    refine ⟨closed x hx (n+1), closed y hy (n+1), ?_, ?_⟩
    · change ‖F a x - F b y‖ ≤ _
      have he' := he.trans (mul_le_of_le_one_left (norm_nonneg _)
        ((mul_le_mul_of_nonneg_left (max_le hx hy) hC).trans hs))
      rw [show F a x - F b y =
        ((F a x - (a + x)) - (F b y - (b + y))) + ((a - b) + (x - y)) by abel]
      exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le he'
        ((IsUltrametricDist.norm_add_le_max _ _).trans (max_le hd le_rfl)))
    · change ‖(F a x - (n+1) • x) - (F b y - (n+1) • y)‖ ≤ _
      rw [succ_nsmul, succ_nsmul, show
        (F a x - (n • x + x)) - (F b y - (n • y + y)) =
        ((F a x - (a + x)) - (F b y - (b + y))) + ((a - n • x) - (b - n • y)) by abel]
      exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le he ih.2.2.2)

theorem jyNSeven_multiple_scale {L : Type*} [NontriviallyNormedField L]
    [NormedSpace L V] (F : V → V → V) (p : ℕ) (C r : ℝ)
    (hC : 0 ≤ C) (hr : C * r < ‖(p : L)‖) (hp : ‖(p : L)‖ < 1)
    (h0 : F 0 0 = 0)
    (hF : ∀ a b x y, ‖a‖ ≤ r → ‖b‖ ≤ r → ‖x‖ ≤ r → ‖y‖ ≤ r →
      ‖(F a x - (a + x)) - (F b y - (b + y))‖ ≤
        C * max (max ‖a‖ ‖x‖) (max ‖b‖ ‖y‖) * max ‖a - b‖ ‖x - y‖)
    {x y : V} (hx : ‖x‖ ≤ r) (hy : ‖y‖ ≤ r) (n : ℕ) :
    ‖(fun z => n7_recursive_multiple F z p)^[n] x -
      (fun z => n7_recursive_multiple F z p)^[n] y‖ = ‖(p : L)‖ ^ n * ‖x - y‖ := by
  have hzero (k : ℕ) : n7_recursive_multiple F 0 k = 0 := by
    induction k with
    | zero => rfl
    | succ k ih => rw [n7_recursive_multiple, ih, h0]
  refine Q484.Main.jxNSeven_iterate_scale (q := (p : L))
    (f := fun z => n7_recursive_multiple F z p) hC hr hp (hzero p) ?_ hx hy n
  intro u v hu hv
  simpa only [Nat.cast_smul_eq_nsmul] using
    (jyNSeven_multiple_pair F C r hC (hr.trans hp).le h0 hF hu hv p).2.2.2

end Q484.AddGauss
