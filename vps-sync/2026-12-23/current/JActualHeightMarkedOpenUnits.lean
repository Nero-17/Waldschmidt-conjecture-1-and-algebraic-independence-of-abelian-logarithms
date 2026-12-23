import JActualHeightMarkedTorusExponent
namespace Q484.Height
theorem actualMarkedOpenUnits {G H : Type*} [CommGroup G] [CommGroup H]
    [TopologicalSpace H] [IsTopologicalGroup H] [CompactSpace H]
    {J : Type*} [Finite J] {C : J → Type*} [∀ j, CommGroup (C j)] [∀ j, Finite (C j)]
    (bad : ∀ j, G →* C j) (loc : G →* H)
    {K : Type*} [NormedField K] (f : H →* K) (hf : Continuous f)
    (hu : ∀ a, ‖f a‖ = 1) (ultra : ∀ a b : K, ‖a+b‖ ≤ max ‖a‖ ‖b‖)
    (r : ℝ) (hr : 0 < r) :
    ∃ n : ℕ, 0 < n ∧ ∀ P : G, (∀ j, bad j (P ^ n) = 1) ∧ ‖f (loc (P ^ n)) - 1‖ < r := by
  let U : Subgroup H := {
    carrier := {x | ‖f x - 1‖ < r}
    one_mem' := by simpa using hr
    mul_mem' := by
      intro a b ha hb
      change ‖f a - 1‖ < r at ha
      change ‖f b - 1‖ < r at hb
      change ‖f (a*b) - 1‖ < r
      rw [map_mul, show f a * f b - 1 = f a * (f b - 1) + (f a - 1) by ring]
      apply lt_of_le_of_lt (ultra _ _)
      rw [norm_mul,hu,one_mul]
      exact max_lt hb ha
    inv_mem' := by
      intro a ha
      change ‖f a - 1‖ < r at ha
      change ‖f (a⁻¹) - 1‖ < r
      have e : f (a⁻¹) - 1 = f (a⁻¹) * (1 - f a) := by
        rw [mul_sub,mul_one,← map_mul,inv_mul_cancel,map_one]
      rw [e,norm_mul,hu,one_mul,norm_sub_rev]
      exact ha }
  have ho : IsOpen (U : Set H) := isOpen_lt (hf.sub continuous_const).norm continuous_const
  exact actualMarkedTorusExponent bad loc U ho
end Q484.Height
