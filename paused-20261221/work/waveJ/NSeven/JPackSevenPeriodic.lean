import JPackSevenShell

open MeasureTheory
namespace Q484.PackSeven

theorem periodic_parts (f g f' : ℝ → ℂ) (z : ℂ)
    (hf : ∀ x ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt f (f' x) x)
    (hg : ∀ x ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt g (-z * g x) x)
    (hfc : ContinuousOn f' (Set.uIcc (0 : ℝ) 1))
    (hend : f 1 * g 1 = f 0 * g 0) :
    (∫ x in (0 : ℝ)..1, f' x * g x) =
      z * (∫ x in (0 : ℝ)..1, f x * g x) := by
  have cf : ContinuousOn f (Set.uIcc (0 : ℝ) 1) :=
    fun x hx => (hf x hx).continuousAt.continuousWithinAt
  have cg : ContinuousOn g (Set.uIcc (0 : ℝ) 1) :=
    fun x hx => (hg x hx).continuousAt.continuousWithinAt
  have hleft : IntervalIntegrable (fun x => f' x * g x) volume 0 1 :=
    (hfc.mul cg).intervalIntegrable
  have hright : IntervalIntegrable (fun x => z * (f x * g x)) volume 0 1 :=
    (continuousOn_const.mul (cf.mul cg)).intervalIntegrable
  have hderiv : ∀ x ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt (fun y => f y * g y) (f' x * g x - z * (f x * g x)) x := by
    intro x hx
    convert (hf x hx).mul (hg x hx) using 1 <;> ring
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hleft.sub hright)
  change (∫ x in (0 : ℝ)..1, f' x * g x - z * (f x * g x)) =
    f 1 * g 1 - f 0 * g 0 at hftc
  rw [intervalIntegral.integral_sub hleft hright,
    intervalIntegral.integral_const_mul, hend, sub_self] at hftc
  exact sub_eq_zero.mp hftc

theorem periodic_decay (F : ℕ → ℝ → ℂ) (g : ℝ → ℂ) (z : ℂ) (q : ℕ) (A B : ℝ)
    (hF : ∀ k < q, ∀ x ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt (F k) (F (k+1) x) x)
    (hc : ∀ k ≤ q, ContinuousOn (F k) (Set.uIcc (0 : ℝ) 1))
    (hg : ∀ x ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt g (-z * g x) x)
    (hend : ∀ k < q, F k 1 * g 1 = F k 0 * g 0)
    (htop : ‖∫ x in (0 : ℝ)..1, F q x * g x‖ ≤ A * B^q)
    (hzero : ‖∫ x in (0 : ℝ)..1, F 0 x * g x‖ ≤ A)
    (hz : 0 < ‖z‖) :
    ‖∫ x in (0 : ℝ)..1, F 0 x * g x‖ ≤ A * min 1 ((B / ‖z‖)^q) := by
  refine parts_bound (fun k => ∫ x in (0 : ℝ)..1, F k x * g x) z q A B ?_ htop hzero hz
  intro k hk
  exact periodic_parts (F k) g (F (k+1)) z (hF k hk) hg (hc (k+1) hk) (hend k hk)

end Q484.PackSeven

