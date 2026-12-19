import Q484.Crystal.PairCMRotateActualN6

namespace Q484.Crystal.NeroFirstCopy
open Q484.JointCrystal Q484.MixedSlots
open scoped PeriodPair

theorem fixedUniqueGtwo {F L : Type} [Field F] [Field L] [Algebra F L]
    [DecidableEq L] [Algebra L ℂ] {E : Fin 3 → WeierstrassCurve.Affine F}
    (ref : ∀ i, CurveBetti (E i) L)
    (hli : ∀ i, LinearIndependent ℝ ![(ref i).Λ (1,0),(ref i).Λ (0,1)])
    (o : Fin 3) (u : ℂ) (hu : u^2 + u + 1 = 0)
    (model : pairCMShortModelN6 ref hli o u) :
    (threeShiftPair ref hli o).g₂ = 0 := by
  let P := threeShiftPair ref hli o
  have cube : u ^ 3 = 1 := by linear_combination (u - 1) * hu
  have ne : u ≠ 1 := by
    intro h
    rw [h] at hu
    norm_num at hu
  have closed (z : ℂ) (hz : z ∈ P.lattice) : u * z ∈ P.lattice := by
    have ker (x : ℂ) : (ref o).exp x = 0 ↔ x ∈ P.lattice := by
      rw [(ref o).exactness]
      change x ∈ Set.range (ref o).Λ ↔ x ∈ ((threeShiftPair ref hli o).lattice : Set ℂ)
      rw [threeShiftPeriods_range ref hli o]
    exact (ker _).mp (pairCMRotateActualN6 ref hli o u hu model z ((ker z).mpr hz))
  let rot : ↥P.lattice → ↥P.lattice := fun z => ⟨u * z.val, closed _ z.property⟩
  have cycle (z : ↥P.lattice) : rot (rot (rot z)) = z := by
    apply Subtype.ext
    change u * (u * (u * z.val)) = z.val
    linear_combination z.val * cube
  let e : ↥P.lattice ≃ ↥P.lattice :=
    ⟨rot, fun z => rot (rot z), cycle, cycle⟩
  have eq : u⁻¹ * P.G 4 = P.G 4 := by
    unfold PeriodPair.G
    rw [← tsum_mul_left]
    refine Eq.trans ?_ (e.tsum_eq (fun z : ↥P.lattice => (z.val ^ 4)⁻¹))
    apply tsum_congr
    intro z
    change u⁻¹ * (z.val ^ 4)⁻¹ = ((u * z.val) ^ 4)⁻¹
    rw [mul_pow, show u ^ 4 = u by rw [show (4 : ℕ) = 3 + 1 by decide, pow_succ, cube, one_mul],
      mul_inv_rev, mul_comm]
  have zero : P.G 4 = 0 := by
    by_contra hn
    have h : u⁻¹ = 1 := mul_right_cancel₀ hn (eq.trans (one_mul _).symm)
    exact ne (inv_eq_one.mp h)
  change 60 * P.G 4 = 0
  rw [zero, mul_zero]

#print axioms fixedUniqueGtwo
end Q484.Crystal.NeroFirstCopy
