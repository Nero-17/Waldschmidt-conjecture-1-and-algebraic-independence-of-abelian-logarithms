import JActualHeightAxisSilverman
open CategoryTheory AlgebraicGeometry Q484.Geometry Q484.Projection.ProjectiveChart
open scoped CategoryTheory.MonObj
namespace Q484.AddChange
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5000000

variable {K : Type} [Field K] [NumberField K] {A : AbelianVariety K} {n : ℕ}
    (e : A.variety.left ⟶ space (Fin n) K)

theorem actualSilvermanOfChartBounds
    (closed : IsClosedImmersion e) (proj : e ≫ projection (Fin n) K = A.variety.hom)
    {I : Type} [Fintype I] (C : I → ℝ)
    (k N : ℕ) (hk : 0 < k) (hN : 4*k ≤ N) (F G : ℝ)
    (forward : ∀ z u v, actualAxisValue e z u → actualAxisValue e (z+z) v →
      (k:ℝ) * v ≤ 4 * k * u + F)
    (reverse : ∀ z u v, actualAxisValue e z u → actualAxisValue e (z+z) v →
      (N:ℝ) * u ≤ ((N-4*k : ℕ):ℝ) * u + k * v + G)
    (charts : ∀ x y u v r s, actualAxisValue e x u → actualAxisValue e y v →
      actualAxisValue e (x+y) r → actualAxisValue e (x-y) s →
      ∃ i, (k:ℝ) * (r+s) ≤ 2 * k * u + 2 * k * v + C i) :
    SilvermanGeometric A ∧ SymmetricHeight A := by
  have pos : (0:ℝ) < k := by exact_mod_cast hk
  refine actualSilvermanFromDuplication e closed proj (max (max F G) 0 / k)
    ((∑ i, max (C i) 0) / k) (div_nonneg (le_max_right _ _) pos.le) ?_ ?_
  · intro z u v hu hv
    have up := forward z u v hu hv
    have lo := reverse z u v hu hv
    rw [Nat.cast_sub hN, Nat.cast_mul, Nat.cast_ofNat] at lo
    apply (le_div_iff₀ pos).mpr
    rw [← abs_of_pos pos, ← abs_mul]
    apply abs_le.mpr
    constructor
    · nlinarith only [lo, (le_max_right F G).trans (le_max_left _ (0:ℝ))]
    · nlinarith only [up, (le_max_left F G).trans (le_max_left _ (0:ℝ))]
  · intro x y u v r s hu hv hr hs
    obtain ⟨i, hi⟩ := charts x y u v r s hu hv hr hs
    have hC : C i ≤ ∑ j, max (C j) 0 :=
      (le_max_left _ _).trans (Finset.single_le_sum (f := fun j => max (C j) 0)
        (fun j _ => le_max_right _ _) (Finset.mem_univ i))
    apply (sub_le_iff_le_add').mp
    apply (le_div_iff₀ pos).mpr
    nlinarith only [hi, hC]

end Q484.AddChange
