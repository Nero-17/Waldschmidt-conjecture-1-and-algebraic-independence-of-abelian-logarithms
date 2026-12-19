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

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem triangular_det_one (b : Basis (Fin n) ℝ E) (u : Fin n → E)
    (h : ∀ i, b i - u i ∈ span ℝ (b '' Set.Iio i)) : b.det u = 1 := by
  have entry (i j : Fin n) (hij : j ≤ i) : b.coord i (u j) = b.coord i (b j) := by
    have hs : span ℝ (b '' Set.Iio j) ≤ LinearMap.ker (b.coord i) := by
      apply span_le.mpr
      rintro _ ⟨k,hk,rfl⟩
      apply LinearMap.mem_ker.mpr
      simp [Basis.coord_apply, (lt_of_lt_of_le (show k < j from hk) hij).ne]
    have he := LinearMap.mem_ker.mp (hs (h j))
    rw [map_sub, sub_eq_zero] at he
    exact he.symm
  have ht : (b.toMatrix u).IsUpperTriangular := by
    intro i j hij
    change b.coord i (u j) = 0
    rw [entry i j hij.le]
    change j < i at hij
    simp [Basis.coord_apply, hij.ne]
  rw [Basis.det_apply, Matrix.det_of_isUpperTriangular ht]
  apply Finset.prod_eq_one
  intro i _
  change b.coord i (u i) = 1
  rw [entry i i le_rfl]
  simp

theorem covolume_orthogonal_product (v u : Fin n → E) (hv : LinearIndependent ℝ v)
    (hs : span ℤ (Set.range v) = L) (ho : Pairwise fun i j => ⟪u i,u j⟫ = 0)
    (ht : ∀ i, v i - u i ∈ span ℝ (v '' Set.Iio i)) :
    ZLattice.covolume L = ∏ i, ‖u i‖ := by
  subst L
  let b := Basis.span (hv.restrict_scalars' ℤ)
  let c := b.ofZLatticeBasis ℝ
  have hc : (c : Fin n → E) = v := by
    ext i
    simp [c, b]
  have hd := finrank_eq_card_basis c
  let e := InnerProductSpace.gramSchmidtOrthonormalBasis hd v
  letI : Fact (finrank ℝ E = n) := ⟨by simpa using hd⟩
  have hu : c.det u = 1 := triangular_det_one c u (by rw [hc]; exact ht)
  have he : e.toBasis.det u = e.toBasis.det v := by
    let f := c.constr ℝ u
    have hf : f ∘ c = u := by ext i; simp [f]
    have hf1 := c.det_comp f c
    rw [hf, hu, Basis.det_self, mul_one] at hf1
    have hf2 := e.toBasis.det_comp f c
    rw [hf, ← hf1, one_mul, hc] at hf2
    exact hf2
  rw [covolume_orthonormal_det _ b e]
  have hb : (fun i => (b i : E)) = v := by ext i; simp [b]
  rw [hb, ← he, ← e.toBasis.orientation.volumeForm_robust' e u,
    e.toBasis.orientation.abs_volumeForm_apply_of_pairwise_orthogonal ho]

end Q484.Unnumbered
