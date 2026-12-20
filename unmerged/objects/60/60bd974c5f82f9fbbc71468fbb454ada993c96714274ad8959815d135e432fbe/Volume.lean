import Mathlib.Algebra.Module.ZLattice.Covolume
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.Analysis.InnerProductSpace.Orientation

noncomputable section
open Module MeasureTheory Submodule
open scoped RealInnerProductSpace
namespace Q484.Unnumbered

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  {ι : Type*} [Fintype ι] [DecidableEq ι]
  (L : Submodule ℤ E) [DiscreteTopology L] [IsZLattice ℝ L]

theorem covolume_orthonormal_det (b : Basis ι ℤ L) (e : OrthonormalBasis ι ℝ E) :
    ZLattice.covolume L = |e.toBasis.det (fun j => (b j : E))| := by
  rw [ZLattice.covolume_eq_det_mul_measureReal L volume b e.toBasis,
    measureReal_congr (ZSpan.fundamentalDomain_ae_parallelepiped e.toBasis volume)]
  have h : volume.real (parallelepiped e.toBasis) = 1 := by
    change (volume (parallelepiped e)).toReal = 1
    rw [e.volume_parallelepiped, ENNReal.toReal_one]
  rw [h, mul_one]
  rfl

theorem covolume_orthonormal_matrix (b : Basis ι ℤ L) (e : OrthonormalBasis ι ℝ E) :
    ZLattice.covolume L = |(Matrix.of fun i j => e.repr (b j : E) i).det| := by
  rw [covolume_orthonormal_det L b e, Basis.det_apply]
  rfl

variable {n : ℕ}

theorem triangular_det_one (b : Basis (Fin n) ℝ E) (u : Fin n → E)
    (h : ∀ i, b i - u i ∈ span ℝ (b '' Set.Iio i)) : b.det u = 1 := by
  have entry (i j : Fin n) (hij : j ≤ i) : b.coord i (u j) = b.coord i (b j) := by
    have hs : span ℝ (b '' Set.Iio j) ≤ LinearMap.ker (b.coord i) := by
      apply span_le.mpr
      rintro _ ⟨k,hk,rfl⟩
      rw [LinearMap.mem_ker]
      simp [Basis.coord_apply, (lt_of_lt_of_le (show k < j from hk) hij).ne,
        (lt_of_lt_of_le (show k < j from hk) hij).ne.symm]
    have he := LinearMap.mem_ker.mp (hs (h j))
    rw [map_sub, sub_eq_zero] at he
    exact he.symm
  have ht : (b.toMatrix u).IsUpperTriangular := by
    intro i j hij
    change b.coord i (u j) = 0
    rw [entry i j hij.le]
    simp [Basis.coord_apply, hij.ne, hij.ne.symm]
  rw [Basis.det_apply, Matrix.det_of_isUpperTriangular ht]
  apply Finset.prod_eq_one
  intro i _
  change b.coord i (u i) = 1
  rw [entry i i le_rfl]
  simp

end Q484.Unnumbered
