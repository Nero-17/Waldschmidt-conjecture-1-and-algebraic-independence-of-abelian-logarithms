import Mathlib

namespace Q484.CrystalFull
open IsLocalRing Matrix

theorem descend72NormCramerN7 {R K ι : Type*} [CommRing R] [IsLocalRing R]
    [Field K] [Fintype ι] [DecidableEq ι]
    (i : R →+* K) (A : Matrix ι ι R) (b : ι → R) (x : ι → K)
    (hd : (A.map (residue R)).det ≠ 0)
    (hx : (A.map i).mulVec x = i ∘ b) :
    ∃ y : ι → R, i ∘ y = x ∧ A.mulVec y = b ∧
      (A.map (residue R)).mulVec (residue R ∘ y) = residue R ∘ b := by
  have hu : IsUnit A.det := by
    apply (residue_ne_zero_iff_isUnit _).mp
    rw [(residue R).map_det]
    exact hd
  let y := A⁻¹.mulVec b
  have hy : A.mulVec y = b := by
    unfold y
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv A hu, Matrix.one_mulVec]
  refine ⟨y, ?_, hy, ?_⟩
  · have hk : IsUnit (A.map i).det := by
      have he : i A.det = (A.map i).det := i.map_det A
      rw [← he]
      exact hu.map i
    apply Matrix.mulVec_injective_iff_isUnit.mpr ((Matrix.isUnit_iff_isUnit_det _).mpr hk)
    rw [hx, ← hy]
    funext k
    simp only [Matrix.mulVec, dotProduct, Function.comp_apply, Matrix.map_apply,
      map_sum, map_mul]
  ·
    rw [← hy]
    funext k
    simp only [Matrix.mulVec, dotProduct, Function.comp_apply, Matrix.map_apply,
      map_sum, map_mul]

#print axioms descend72NormCramerN7
end Q484.CrystalFull
