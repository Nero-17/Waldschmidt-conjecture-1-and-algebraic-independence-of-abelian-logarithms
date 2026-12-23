import Q484.Unnumbered.Volume
import Mathlib.LinearAlgebra.Dual.Lemmas
namespace Q484.OneEquation
open Module Submodule Q484.Unnumbered
open scoped RealInnerProductSpace

/-- The two adapted orthogonalizations use the same kernel vectors.
The final lattice vector maps to the positive integral generator. -/
theorem n15_kernel {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (L : Submodule ℤ E) [DiscreteTopology L] [IsZLattice ℝ L]
    (Φ : E →L[ℝ] ℝ) (K : Submodule ℤ (LinearMap.ker Φ.toLinearMap))
    [DiscreteTopology K] [IsZLattice ℝ K]
    (sat : ∀ x : LinearMap.ker Φ.toLinearMap, x ∈ K ↔ (x : E) ∈ L)
    {n : ℕ} (v u : Fin (n+1) → E)
    (w t : Fin n → LinearMap.ker Φ.toLinearMap)
    (hv : LinearIndependent ℝ v) (hs : span ℤ (Set.range v) = L)
    (ho : Pairwise fun i j => ⟪u i,u j⟫ = 0)
    (ht : ∀ i, v i - u i ∈ span ℝ (v '' Set.Iio i))
    (hw : LinearIndependent ℝ w) (hk : span ℤ (Set.range w) = K)
    (hop : Pairwise fun i j => ⟪t i,t j⟫ = 0)
    (htp : ∀ i, w i - t i ∈ span ℝ (w '' Set.Iio i))
    (initialBasis : ∀ i : Fin n, v i.castSucc = (w i : E))
    (common : ∀ i : Fin n, u i.castSucc = (t i : E))
    (g : ℕ) (hg : 0 < g) (lift : Φ (v (Fin.last n)) = g) :
    finrank ℝ (LinearMap.ker Φ.toLinearMap) + 1 = finrank ℝ E ∧
    K = L.comap ((LinearMap.ker Φ.toLinearMap).subtype.restrictScalars ℤ) ∧
    ZLattice.covolume K ≤ ‖Φ‖ * ZLattice.covolume L := by
  have hgen : (1 : ℝ) ≤ Φ (v (Fin.last n)) := by
    rw [lift]
    exact_mod_cast (show 1 ≤ g from hg)
  have hn : Φ.toLinearMap ≠ 0 := by
    intro h
    have hz : Φ (v (Fin.last n)) = 0 := DFunLike.congr_fun h _
    linarith
  refine ⟨Module.Dual.finrank_ker_add_one_of_ne_zero hn, ?_, ?_⟩
  · ext x
    exact sat x
  have hspan : span ℝ (v '' Set.Iio (Fin.last n)) ≤ LinearMap.ker Φ.toLinearMap := by
    apply span_le.mpr
    rintro _ ⟨i,hi,rfl⟩
    obtain ⟨j,rfl⟩ := Fin.eq_castSucc_of_ne_last (ne_of_lt (show i < Fin.last n from hi))
    rw [initialBasis]
    exact (w j).property
  have he : Φ (v (Fin.last n)) = Φ (u (Fin.last n)) := by
    have hz : Φ (v (Fin.last n) - u (Fin.last n)) = 0 :=
      LinearMap.mem_ker.mp (hspan (ht _))
    rwa [map_sub,sub_eq_zero] at hz
  rw [he] at hgen
  have hb := hgen.trans ((le_abs_self _).trans (Φ.le_opNorm (u (Fin.last n))))
  rw [covolume_orthogonal_product K w t hw hk hop htp,
      covolume_orthogonal_product L v u hv hs ho ht, Fin.prod_univ_castSucc]
  simp only [common]
  calc
    _ = (∏ i, ‖t i‖) * 1 := (mul_one _).symm
    _ ≤ (∏ i, ‖t i‖) * (‖Φ‖ * ‖u (Fin.last n)‖) :=
      mul_le_mul_of_nonneg_left hb (Finset.prod_nonneg fun _ _ => norm_nonneg _)
    _ = _ := mul_left_comm (∏ i, ‖t i‖) ‖Φ‖ ‖u (Fin.last n)‖
#print axioms n15_kernel
end Q484.OneEquation
