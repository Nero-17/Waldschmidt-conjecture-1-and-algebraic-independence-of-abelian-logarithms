import JVTreeSchemePoint
import JVTreeOrigin

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Q484.Geometry.AbelianVariety

variable {K L M : Type} [Field K] [Field L] [Field M] [Algebra K L] [Algebra K M]

noncomputable def twoKernelPrecomp (B : AbelianVariety K)
    (u : Spec (CommRingCat.of M) ⟶ Spec (CommRingCat.of L))
    (hu : u ≫ fieldSpecMap K L = fieldSpecMap K M)
    (x : {x : B.pointsOver L // (2 : ℕ) • x = 0}) :
    {y : B.pointsOver M // (2 : ℕ) • y = 0} := by
  refine (B.pointsOver_two_kernel_equiv_scheme M).symm
    ⟨u ≫ x.val.toMul.left, ?_, ?_⟩
  · rw [Category.assoc, Over.w]
    exact hu
  · have hx : x.val.toMul.left ≫ (B.multiplication 2).left = (0 : B.pointsOver L).toMul.left :=
      (B.pointsOver_nsmul_zero_iff_comp 2 x.val).mp x.property
    rw [Category.assoc, hx,
      B.tree_origin_base_change L, B.tree_origin_base_change M, ← Category.assoc, hu]

theorem twoKernelPrecomp_natural (B : AbelianVariety K)
    (u : Spec (CommRingCat.of M) ⟶ Spec (CommRingCat.of L))
    (hu : u ≫ fieldSpecMap K L = fieldSpecMap K M)
    (x : {x : B.pointsOver L // (2 : ℕ) • x = 0}) :
    (B.pointsOver_two_kernel_equiv_scheme M (B.twoKernelPrecomp u hu x)).val =
      u ≫ (B.pointsOver_two_kernel_equiv_scheme L x).val := by
  unfold twoKernelPrecomp
  rw [Equiv.apply_symm_apply]
  rfl

end Q484.Geometry.AbelianVariety
