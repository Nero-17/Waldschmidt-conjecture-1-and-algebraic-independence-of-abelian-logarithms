import JActualHeightMarkedTorusExponent
namespace Q484.Height
theorem actualMarkedFiniteUnits {G H : Type*} [CommGroup G] [CommGroup H]
    [TopologicalSpace H] [IsTopologicalGroup H] [CompactSpace H]
    {J : Type*} [Finite J] {C : J → Type*} [∀ j, CommGroup (C j)] [∀ j, Finite (C j)]
    (bad : ∀ j, G →* C j) (loc : G →* H)
    {K : Type*} [NormedField K] {I : Type*} [Finite I] (F : I → H →* K) (hc : ∀ i, Continuous (F i))
    (units : ∀ i a, ‖F i a‖ = 1) (ultra : ∀ a b : K, ‖a+b‖ ≤ max ‖a‖ ‖b‖)
    (radius : I → ℝ) (pos : ∀ i, 0 < radius i) :
    ∃ n : ℕ, 0 < n ∧ ∀ P : G, (∀ j, bad j (P ^ n) = 1) ∧ ∀ i, ‖F i (loc (P ^ n)) - 1‖ < radius i := by
  let U : Subgroup H := {
    carrier := {x | ∀ i, ‖F i x - 1‖ < radius i}
    one_mem' := by
      intro i
      simpa using pos i
    mul_mem' := by
      intro a b ha hb i
      rw [map_mul, show F i a * F i b - 1 = F i a * (F i b - 1) + (F i a - 1) by ring]
      apply lt_of_le_of_lt (ultra _ _)
      rw [norm_mul,units,one_mul]
      exact max_lt (hb i) (ha i)
    inv_mem' := by
      intro a ha i
      have e : F i (a⁻¹) - 1 = F i (a⁻¹) * (1 - F i a) := by
        rw [mul_sub,mul_one,← map_mul,inv_mul_cancel,map_one]
      rw [e,norm_mul,units,one_mul,norm_sub_rev]
      exact ha i }
  have ho : IsOpen (U : Set H) := by
    have eq : (U : Set H) = ⋂ i, {x : H | ‖F i x - 1‖ < radius i} := by
      ext x
      rw [Set.mem_iInter]
      rfl
    rw [eq]
    apply isOpen_iInter_of_finite
    intro i
    exact isOpen_lt ((hc i).sub continuous_const).norm continuous_const
  exact actualMarkedTorusExponent bad loc U ho
end Q484.Height

